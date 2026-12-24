#!/usr/bin/env bash
# Provisions the external computer-algebra comparands for M25 into a user prefix.
#
# No root is needed: every dependency is built from a pinned source tarball or a pinned git
# commit and installed under ${ZEEBRA_EXT_PREFIX}. Nothing here is linked into Zeebra — the
# comparands are run as separate processes (docs/research/external-provenance-policy.md §7),
# which is what makes the GPL ones (msolve, Groebner.jl, Singular) usable at all.
#
# Idempotent: each step checks for its own installed artefact and skips if present.
# Re-running after a partial failure resumes from the first missing artefact.
#
#   provision.sh                 every step
#   provision.sh msolve          the named steps only: gmp mpfr flint autotools msolve julia
#                                sagebrush singular
#   ZEEBRA_EXT_MSOLVE_VERSION=0.11.0 provision.sh msolve
#                                the previous msolve pin beside the current one, as
#                                bin/msolve-0.11.0; bin/msolve stays the current pin

set -euo pipefail

PREFIX="${ZEEBRA_EXT_PREFIX:-$HOME/.local/opt/zeebra-ext}"
SRC="$PREFIX/src"
BUILD="$PREFIX/build"
JOBS="${ZEEBRA_EXT_JOBS:-32}"

# --- pinned versions -------------------------------------------------------------------------
# Every sha256 below was recorded from the file this script downloads, on 2026-11-06.
readonly GMP_VERSION=6.3.0
readonly GMP_SHA256=a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
readonly MPFR_VERSION=4.2.2
readonly MPFR_SHA256=b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01
readonly FLINT_VERSION=3.6.0
readonly FLINT_SHA256=b95e2c7792f5eea4a1c8d2d42c4098434756832e57a094b295eb5dfdc9b4c36b
# msolve: the pin is what bin/msolve runs. 0.12.0 is GitHub's archive of tag v0.12.0, commit
# ee8e27aa2ce80b480860f7d1f416fc539603553d, sha256 recorded from the downloaded file on
# 2026-12-23 (#2256). 0.11.0 is the preconfigured msolve.lip6.fr tarball, kept installable so
# one session can read the old pin against the new.
readonly MSOLVE_PIN=0.12.0
readonly MSOLVE_VERSION="${ZEEBRA_EXT_MSOLVE_VERSION:-$MSOLVE_PIN}"
readonly MSOLVE_0_12_0_SHA256=59d2b3d6e9cc44e37c0fd2d9c545a2a56b0938fa0e59efade70c0584d3c6b7ba
readonly MSOLVE_0_11_0_SHA256=0f32011c4333efb662ce8f5febf6b5dc1a8e6f1e4a935361b9af5009bd5cdb98
# The compiler target msolve's SIMD kernels follow (see provision_msolve).
readonly MSOLVE_CFLAGS="${ZEEBRA_EXT_MSOLVE_CFLAGS:--O2 -march=native}"
# Recorded from the files this script downloads, on 2026-12-23; msolve 0.12.0's release is not
# preconfigured, so `autoreconf` has to run.
readonly AUTOCONF_VERSION=2.72
readonly AUTOCONF_SHA256=ba885c1319578d6c94d46e9b0dceb4014caafe2490e437a0dbca3f270a223f5a
readonly AUTOMAKE_VERSION=1.18.1
readonly AUTOMAKE_SHA256=168aa363278351b89af56684448f525a5bce5079d0b6842bd910fdd3f1646887
readonly LIBTOOL_VERSION=2.5.4
readonly LIBTOOL_SHA256=f81f5860666b0bc7d84baddefa60d1cb9fa6fceb2398cc3baca6afaa60266675
readonly JULIA_VERSION=1.11.7
readonly JULIA_SHA256=aa5924114ecb89fd341e59aa898cd1882b3cb622ca4972582c1518eff5f68c05
readonly GROEBNER_JL_VERSION=0.10.11
readonly ABSTRACTALGEBRA_JL_VERSION=0.50.5
readonly SAGEBRUSH_COMMIT=86d9f1c787030752dcaab1ddb8d99cf1b7fa5e1b

# The ISA floor the Sagebrush driver is built at, which must match Zeebra's own.
#
# Zeebra's `.cargo/config.toml` sets `-C target-cpu=x86-64-v3` for x86_64; the driver is built
# outside that worktree and inherits nothing, so the floor is passed explicitly (#385, and
# `provision_sagebrush` for why). Overridable for a host that cannot run v3, but then **both**
# sides have to move: a comparison is only a comparison of algorithms when the floors agree.
readonly DRIVER_TARGET_CPU="${ZEEBRA_EXT_DRIVER_TARGET_CPU:-x86-64-v3}"

# GMP 6.3.0 and MPFR 4.2.2 predate C23 and their configure probes call a declared-`()` function
# with arguments, which GCC 15+ rejects outright rather than warning about ("too many arguments
# to function 'g'; expected 0, have 6"). Without this GMP's configure ends in "could not find a
# working compiler". msolve's own sources build clean under C23 but are kept on the same
# standard as the libraries they link.
readonly C_STD="-std=gnu17"

INSTALLED=()
SKIPPED=()

log()  { printf '[provision] %s\n' "$*"; }
note() { INSTALLED+=("$1"); }
skip() { SKIPPED+=("$1"); }

# fetch <filename> <sha256> <url>...
#
# Tries each URL in turn. gmplib.org in particular drops connections mid-transfer
# ("OpenSSL SSL_read: ... unexpected eof while reading"), which under `set -e` aborts the whole
# run, so every source that has an official mirror is given one. The sha256 is what makes a
# mirror safe to use: a wrong file fails the check rather than being installed.
fetch() {
  local out="$SRC/$1" want="$2" got url
  shift 2
  if [ -f "$out" ]; then
    got="$(sha256sum "$out" | cut -d' ' -f1)"
    if [ "$got" = "$want" ]; then
      return 0
    fi
    log "checksum mismatch for ${out##*/}, re-downloading"
    rm -f "$out"
  fi
  for url in "$@"; do
    log "downloading ${out##*/} from ${url%%/*}//${url#*//}"
    if curl -fsSL --retry 3 --retry-delay 2 --retry-all-errors -o "$out" "$url"; then
      got="$(sha256sum "$out" | cut -d' ' -f1)"
      if [ "$got" = "$want" ]; then
        return 0
      fi
      echo "provision: sha256 mismatch for ${out##*/} from $url" >&2
      echo "  expected $want" >&2
      echo "  got      $got" >&2
      rm -f "$out"
    fi
    log "failed from $url"
  done
  echo "provision: could not download ${out##*/} from any mirror" >&2
  exit 1
}

mkdir -p "$PREFIX/bin" "$SRC" "$BUILD"

# --- GMP -------------------------------------------------------------------------------------
provision_gmp() {
  if [ -f "$PREFIX/include/gmp.h" ]; then skip "GMP $GMP_VERSION"; return 0; fi
  fetch "gmp-$GMP_VERSION.tar.xz" "$GMP_SHA256" \
        "https://ftp.gnu.org/gnu/gmp/gmp-$GMP_VERSION.tar.xz" \
        "https://gmplib.org/download/gmp/gmp-$GMP_VERSION.tar.xz"
  tar xf "$SRC/gmp-$GMP_VERSION.tar.xz" -C "$SRC"
  rm -rf "$BUILD/gmp"; mkdir -p "$BUILD/gmp"
  log "building GMP $GMP_VERSION"
  (
    cd "$BUILD/gmp"
    CC="gcc $C_STD" "$SRC/gmp-$GMP_VERSION/configure" --prefix="$PREFIX" --enable-cxx
    make "-j$JOBS"
    make install
  ) > "$BUILD/gmp.log" 2>&1
  note "GMP $GMP_VERSION"
}

# --- MPFR ------------------------------------------------------------------------------------
# FLINT needs MPFR as well as GMP; a modern FLINT does not bundle it, so it is built here.
provision_mpfr() {
  if [ -f "$PREFIX/include/mpfr.h" ]; then skip "MPFR $MPFR_VERSION"; return 0; fi
  fetch "mpfr-$MPFR_VERSION.tar.xz" "$MPFR_SHA256" \
        "https://ftp.gnu.org/gnu/mpfr/mpfr-$MPFR_VERSION.tar.xz" \
        "https://www.mpfr.org/mpfr-$MPFR_VERSION/mpfr-$MPFR_VERSION.tar.xz"
  tar xf "$SRC/mpfr-$MPFR_VERSION.tar.xz" -C "$SRC"
  rm -rf "$BUILD/mpfr"; mkdir -p "$BUILD/mpfr"
  log "building MPFR $MPFR_VERSION"
  (
    cd "$BUILD/mpfr"
    CC="gcc $C_STD" "$SRC/mpfr-$MPFR_VERSION/configure" --prefix="$PREFIX" --with-gmp="$PREFIX"
    make "-j$JOBS"
    make install
  ) > "$BUILD/mpfr.log" 2>&1
  note "MPFR $MPFR_VERSION"
}

# --- FLINT -----------------------------------------------------------------------------------
# The release tarball ships a generated `configure`, so no autotools are needed. This matters:
# this machine has no autoconf/automake/libtool and no root, and automake 1.17/1.18 cannot even
# run under Perl 5.42 (core `threads` was removed), so a git checkout would be a dead end.
provision_flint() {
  if [ -f "$PREFIX/include/flint/nmod.h" ]; then skip "FLINT $FLINT_VERSION"; return 0; fi
  fetch "flint-$FLINT_VERSION.tar.gz" "$FLINT_SHA256" \
        "https://github.com/flintlib/flint/releases/download/v$FLINT_VERSION/flint-$FLINT_VERSION.tar.gz" \
        "https://flintlib.org/download/flint-$FLINT_VERSION.tar.gz"
  tar xzf "$SRC/flint-$FLINT_VERSION.tar.gz" -C "$SRC"
  log "building FLINT $FLINT_VERSION (slow: several minutes)"
  (
    cd "$SRC/flint-$FLINT_VERSION"
    ./configure --prefix="$PREFIX" --with-gmp="$PREFIX" --with-mpfr="$PREFIX" --disable-static
    make "-j$JOBS"
    make install
  ) > "$BUILD/flint.log" 2>&1
  note "FLINT $FLINT_VERSION"
}

# --- autotools -------------------------------------------------------------------------------
# msolve 0.12.0 is released unconfigured, so its `./autogen.sh` (`autoreconf -fiv`) needs
# autoconf, automake and libtool. Built into the prefix; a system `m4` and `perl` are assumed.
provision_autotools() {
  if [ -x "$PREFIX/bin/autoreconf" ] && [ -x "$PREFIX/bin/automake" ] &&
     [ -x "$PREFIX/bin/libtoolize" ]; then
    skip "autoconf, automake, libtool"
    return 0
  fi
  local name version sha
  for name in autoconf automake libtool; do
    case "$name" in
      autoconf) version=$AUTOCONF_VERSION sha=$AUTOCONF_SHA256 ;;
      automake) version=$AUTOMAKE_VERSION sha=$AUTOMAKE_SHA256 ;;
      libtool)  version=$LIBTOOL_VERSION  sha=$LIBTOOL_SHA256 ;;
    esac
    fetch "$name-$version.tar.xz" "$sha" \
          "https://ftp.gnu.org/gnu/$name/$name-$version.tar.xz" \
          "https://ftpmirror.gnu.org/$name/$name-$version.tar.xz"
    tar xf "$SRC/$name-$version.tar.xz" -C "$SRC"
    log "building $name $version"
    (
      cd "$SRC/$name-$version"
      PATH="$PREFIX/bin:$PATH" ./configure --prefix="$PREFIX"
      PATH="$PREFIX/bin:$PATH" make "-j$JOBS"
      PATH="$PREFIX/bin:$PATH" make install
    ) > "$BUILD/$name.log" 2>&1
    note "$name $version"
  done
}

# A Perl built with ithreads makes automake `require threads` and Thread::Queue at start-up, and
# some distributions package those modules apart from perl itself (Fedora 44: perl-threads,
# perl-Thread-Queue), so automake dies in `Can't locate threads.pm` with no root to install
# them. automake only *uses* threads under AUTOMAKE_JOBS, which is unset here, so two empty
# modules on PERL5LIB are enough. Prints the directory to add, or nothing when Perl has both.
perl_thread_stubs() {
  if perl -Mthreads -MThread::Queue -e 1 > /dev/null 2>&1; then return 0; fi
  local stubs="$BUILD/perl-thread-stubs"
  mkdir -p "$stubs/Thread"
  # shellcheck disable=SC2016  # Perl source: the $ is Perl's.
  printf 'package threads;\nour $VERSION = "0";\nsub import {}\nsub tid { 0 }\n1;\n' \
    > "$stubs/threads.pm"
  # shellcheck disable=SC2016
  printf 'package Thread::Queue;\nour $VERSION = "0";\nsub import {}\n1;\n' \
    > "$stubs/Thread/Queue.pm"
  printf '%s\n' "$stubs"
}

# --- msolve ----------------------------------------------------------------------------------
# Each version has its own prefix, $PREFIX/msolve-<version>, because the versions install
# libraries of the same name (libmsolve, libneogb); bin/msolve-<version> links to its binary
# and bin/msolve to the pin's. -Wl,-rpath bakes both library directories into the binary, so
# msolve runs with no LD_LIBRARY_PATH.
#
# 0.12.0's configure no longer probes the build CPU (msolve #367): the SIMD kernels follow the
# compiler target, and a build without target flags silently gets the scalar ones. So the
# target is passed (MSOLVE_CFLAGS), and the flags and the kernels configure lists are written
# beside the binary in bin/msolve-<version>.build.
#
# 0.11.0 is the *preconfigured* msolve.lip6.fr distribution (INSTALL, "If you are working on a
# distribution"), built as it was pinned: no target flags, its own CPU probe.
provision_msolve() {
  local version="$MSOLVE_VERSION" own="$PREFIX/msolve-$MSOLVE_VERSION" legacy="$PREFIX/bin/msolve"
  # An install from before the per-version layout: a plain file in bin/ with its libraries in
  # $PREFIX/lib. It keeps working under a versioned name, and bin/msolve stays in place until
  # the pin's link replaces it below, so a session running msolve meanwhile still finds one.
  if [ -f "$legacy" ] && [ ! -L "$legacy" ]; then
    local found
    found="$("$legacy" -V 2> /dev/null | head -1)"
    if [ -n "$found" ] && [ ! -e "$PREFIX/bin/msolve-$found" ]; then
      log "keeping the unversioned msolve $found as bin/msolve-$found"
      cp -p "$legacy" "$PREFIX/bin/msolve-$found"
    fi
  fi
  if [ -x "$PREFIX/bin/msolve-$version" ]; then
    skip "msolve $version"
  else
    local sha stubs=""
    case "$version" in
      0.12.0)
        sha=$MSOLVE_0_12_0_SHA256
        fetch "msolve-$version.tar.gz" "$sha" \
              "https://github.com/algebraic-solving/msolve/archive/refs/tags/v$version.tar.gz"
        ;;
      0.11.0)
        sha=$MSOLVE_0_11_0_SHA256
        fetch "msolve-$version.tar.gz" "$sha" \
              "https://msolve.lip6.fr/downloads/v$version/msolve-$version.tar.gz"
        ;;
      *)
        echo "provision: no recorded sha256 for msolve $version (pinned: 0.12.0, 0.11.0)" >&2
        exit 1
        ;;
    esac
    tar xzf "$SRC/msolve-$version.tar.gz" -C "$SRC"
    local unconfigured=0
    if [ ! -x "$SRC/msolve-$version/configure" ]; then
      unconfigured=1
      provision_autotools
      stubs="$(perl_thread_stubs)"
    fi
    log "building msolve $version"
    (
      cd "$SRC/msolve-$version"
      if [ "$unconfigured" = 1 ]; then
        PATH="$PREFIX/bin:$PATH" PERL5LIB="$stubs${PERL5LIB:+:$PERL5LIB}" ./autogen.sh
      fi
      if [ "$version" = 0.11.0 ]; then
        CC="gcc $C_STD" ./configure --prefix="$own" \
          CPPFLAGS="-I$PREFIX/include" \
          LDFLAGS="-L$PREFIX/lib -Wl,-rpath,$own/lib -Wl,-rpath,$PREFIX/lib"
      else
        CC="gcc $C_STD" ./configure --prefix="$own" \
          CFLAGS="$MSOLVE_CFLAGS" \
          CPPFLAGS="-I$PREFIX/include" \
          LDFLAGS="-L$PREFIX/lib -Wl,-rpath,$own/lib -Wl,-rpath,$PREFIX/lib"
      fi
      make "-j$JOBS"
      make install
    ) > "$BUILD/msolve-$version.log" 2>&1
    ln -sfn "../msolve-$version/bin/msolve" "$PREFIX/bin/msolve-$version"
    {
      echo "version=$("$PREFIX/bin/msolve-$version" -V | head -1)"
      echo "source=msolve-$version.tar.gz sha256=$sha"
      echo "cc=gcc $C_STD ($(gcc --version | head -1))"
      if [ "$version" = 0.11.0 ]; then
        echo "cflags=configure's default"
      else
        echo "cflags=$MSOLVE_CFLAGS"
      fi
      # 0.12.0 names its kernels in one line; 0.11.0 only answers its per-feature probes.
      grep -E '^configure: SIMD kernels:|^checking whether .*(avx|AVX).*\.\.\. ' \
        "$BUILD/msolve-$version.log" | sed 's/^configure: SIMD kernels:/kernels=/' || true
      echo "binary_sha256=$(sha256sum "$own/bin/msolve" | cut -d' ' -f1)"
    } > "$PREFIX/bin/msolve-$version.build"
    note "msolve $version"
  fi
  # bin/msolve is the pin and nothing else: provisioning another version leaves it alone.
  if [ -x "$PREFIX/bin/msolve-$MSOLVE_PIN" ]; then
    ln -sfn "msolve-$MSOLVE_PIN" "$PREFIX/bin/msolve"
  fi
}

# --- Julia + Groebner.jl ---------------------------------------------------------------------
# The generic linux-x86_64 tarball needs no root. JULIA_DEPOT_PATH under the prefix keeps the
# package set out of ~/.julia, so provisioning cannot disturb a user's own Julia install.
provision_julia() {
  if [ -x "$PREFIX/julia-$JULIA_VERSION/bin/julia" ]; then
    skip "Julia $JULIA_VERSION"
  else
    local short="${JULIA_VERSION%.*}"
    fetch "julia-$JULIA_VERSION-linux-x86_64.tar.gz" "$JULIA_SHA256" \
          "https://julialang-s3.julialang.org/bin/linux/x64/$short/julia-$JULIA_VERSION-linux-x86_64.tar.gz"
    log "installing Julia $JULIA_VERSION"
    tar xzf "$SRC/julia-$JULIA_VERSION-linux-x86_64.tar.gz" -C "$PREFIX"
    note "Julia $JULIA_VERSION"
  fi
  ln -sf "$PREFIX/julia-$JULIA_VERSION/bin/julia" "$PREFIX/bin/julia"

  local depot="$PREFIX/julia-depot"
  if [ -f "$depot/environments/v${JULIA_VERSION%.*}/Manifest.toml" ] &&
     grep -q "AbstractAlgebra" "$depot/environments/v${JULIA_VERSION%.*}/Project.toml" 2>/dev/null; then
    skip "Groebner.jl $GROEBNER_JL_VERSION"
    return 0
  fi
  mkdir -p "$depot"
  log "installing Groebner.jl $GROEBNER_JL_VERSION and AbstractAlgebra $ABSTRACTALGEBRA_JL_VERSION"
  # AbstractAlgebra is a direct dependency on purpose: Groebner.jl takes its polynomials from a
  # ring, and does not re-export polynomial_ring, so a script needs it in the environment.
  JULIA_DEPOT_PATH="$depot" "$PREFIX/julia-$JULIA_VERSION/bin/julia" -e "
    using Pkg
    Pkg.add([
      PackageSpec(name=\"Groebner\",         version=\"$GROEBNER_JL_VERSION\"),
      PackageSpec(name=\"AbstractAlgebra\",  version=\"$ABSTRACTALGEBRA_JL_VERSION\"),
    ])
    Pkg.status()
  " > "$BUILD/groebner-jl.log" 2>&1
  note "Groebner.jl $GROEBNER_JL_VERSION + AbstractAlgebra $ABSTRACTALGEBRA_JL_VERSION"
}

# --- Sagebrush -------------------------------------------------------------------------------
# Not on crates.io, so the repository is cloned at a pinned commit. Its Groebner engine
# (engine/mpoly) is a library with no CLI — engine/cli builds a `sagebrush` binary but depends
# only on bigint/modsym/ap/par and exposes no Groebner entry point — so Zeebra's own small
# driver (tools/external/sagebrush-driver, MIT, committed in this repository) calls
# f4::groebner_p. CARGO_TARGET_DIR is pinned inside the prefix so this build can never share
# or invalidate Zeebra's own target directory.
provision_sagebrush() {
  local driver_src repo="$SRC/sagebrush"
  driver_src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/sagebrush-driver"

  if [ ! -d "$repo/.git" ]; then
    log "cloning Sagebrush at $SAGEBRUSH_COMMIT"
    git clone --quiet https://github.com/sagemathinc/sagebrush.git "$repo"
  fi
  if [ "$(git -C "$repo" rev-parse HEAD)" != "$SAGEBRUSH_COMMIT" ]; then
    git -C "$repo" fetch --quiet origin
    git -C "$repo" checkout --quiet --detach "$SAGEBRUSH_COMMIT"
    note "Sagebrush @ ${SAGEBRUSH_COMMIT:0:8}"
  else
    skip "Sagebrush @ ${SAGEBRUSH_COMMIT:0:8}"
  fi

  # The driver is copied rather than built in place so the repository stays clean and the
  # pinned path dependency below resolves to the prefix.
  mkdir -p "$PREFIX/sagebrush-driver/src"
  cp "$driver_src/Cargo.toml" "$PREFIX/sagebrush-driver/Cargo.toml"
  cp "$driver_src/src/main.rs" "$PREFIX/sagebrush-driver/src/main.rs"

  log "building the Sagebrush Groebner driver at $DRIVER_TARGET_CPU"
  # RUSTC_WRAPPER="" defeats a globally configured sccache, which keys on CARGO_TARGET_DIR and
  # would otherwise produce a stale rlib here.
  #
  # This build is **outside Zeebra's worktree**, which is #352's third route to a lost ISA floor:
  # cargo resolves config from the invocation directory upward, so `cd "$PREFIX/sagebrush-driver"`
  # inherits none of `/.cargo/config.toml`, and the profiles come from the driver's own
  # `Cargo.toml`. Until #385 that meant the comparand was built at baseline `x86-64` with no LTO
  # while Zeebra's own side of every comparison was built at `x86-64-v3` under fat LTO at one
  # codegen unit — and `docs/research/external-comparison-protocol.md` is explicit that a
  # comparison between a tool built for its distribution's baseline and one built for the host is
  # not a comparison of algorithms.
  #
  # #385 resolved it by **matching the floor** rather than recording the asymmetry: the rustflag is
  # passed here, the profiles are restated in the driver's own `Cargo.toml`, and the recipe is
  # "An out-of-tree measurement harness" in docs/guide/development.md. Raising the comparand's
  # floor makes the comparand *faster*, so it is not a self-serving change.
  #
  # `--profile release-fat` (#1173): the installed driver is the head-to-head instrument, and a
  # head-to-head is fat LTO at one codegen unit on both sides. `--release` here would now be the
  # thin development profile.
  #
  # Two things make it checkable rather than asserted. The driver echoes its own compile-time
  # `#isa floor:` — the only sound instrument, since a census of the artifact cannot tell an
  # explicitly dispatched `#[target_feature]` kernel from a raised floor (#385) — and the adapter
  # requires driver contract 3, so an installed binary predating this build is refused rather than
  # measured. Every Sagebrush row recorded before this change was taken at the baseline floor and
  # says so through its own `ToolVersion`; re-taking them is #520.
  (
    cd "$PREFIX/sagebrush-driver"
    RUSTC_WRAPPER="" \
    CARGO_TARGET_DIR="$PREFIX/cargo-target" \
    RUSTUP_TOOLCHAIN="${ZEEBRA_EXT_RUST_TOOLCHAIN:-stable}" \
      cargo build --profile release-fat \
        --config "target.\"cfg(target_arch = \\\"x86_64\\\")\".rustflags = [\"-C\", \"target-cpu=$DRIVER_TARGET_CPU\"]"
  ) > "$BUILD/sagebrush-driver.log" 2>&1
  ln -sf "$PREFIX/cargo-target/release-fat/sagebrush-gb-driver" "$PREFIX/bin/sagebrush-gb-driver"
  log "the driver is built at target-cpu=$DRIVER_TARGET_CPU under release-fat (fat LTO, one codegen unit) —"
  log "the floor and profile of Zeebra's side of a head-to-head (#385, #1173); it echoes #isa floor: per run"
  note "sagebrush-gb-driver"
}

# --- Singular --------------------------------------------------------------------------------
# Not provisioned: it is a system package here and building it would duplicate a working
# install. Reported so the summary says what the smoke test can actually run.
check_singular() {
  if command -v Singular > /dev/null 2>&1; then
    skip "Singular (system: $(Singular --version 2>&1 | head -1 | sed 's/^Singular *//'))"
  else
    log "WARNING: Singular is not on PATH; its smoke test will be skipped"
  fi
}

STEPS=("$@")
if [ "${#STEPS[@]}" -eq 0 ]; then
  STEPS=(gmp mpfr flint msolve julia sagebrush singular)
fi
for step in "${STEPS[@]}"; do
  case "$step" in
    gmp|mpfr|flint|autotools|msolve|julia|sagebrush) "provision_$step" ;;
    singular) check_singular ;;
    *) echo "provision: unknown step '$step'" >&2; exit 2 ;;
  esac
done

echo
echo "prefix: $PREFIX"
if [ "${#INSTALLED[@]}" -gt 0 ]; then
  echo "installed:"
  printf '  + %s\n' "${INSTALLED[@]}"
fi
if [ "${#SKIPPED[@]}" -gt 0 ]; then
  echo "already present:"
  printf '  = %s\n' "${SKIPPED[@]}"
fi
echo
echo "next: source tools/external/env.sh, then run tools/external/smoke/smoke.sh"
