//! Stamps the concrete cargo profile into the library as `ZEEBRA_BUILD_PROFILE` (#1172).
//!
//! Cargo tells a build script `PROFILE` (`debug` or `release`) and `OPT_LEVEL`, but not `lto` or
//! `codegen-units`, which are what changed meaning when the release profile did (#1170). The
//! resolver reads them from `Cargo.toml` and the `CARGO_PROFILE_*` overrides, and whether the build
//! is incremental from `CARGO_INCREMENTAL` and the profile (#1629); it lives under
//! `src/` so the library's tests exercise the same code.
//!
//! It also chooses the linker and link flags for this package's own debug executables on Apple
//! targets (#2563, #2601).

#[path = "src/util/build_profile/resolve.rs"]
mod resolve;

#[path = "src/util/build_profile/link.rs"]
mod link;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=src/util/build_profile/resolve.rs");
    println!("cargo:rerun-if-changed=src/util/build_profile/link.rs");
    println!("cargo:rerun-if-changed=Cargo.toml");
    println!("cargo:rerun-if-env-changed=CARGO_ENCODED_RUSTFLAGS");

    let out_dir = std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR");
    let manifest_dir =
        std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    let manifest = std::fs::read_to_string(std::path::Path::new(&manifest_dir).join("Cargo.toml"))
        .expect("read Cargo.toml");
    let env = |name: &str| std::env::var(name).ok();

    let observed = env("OPT_LEVEL").unwrap_or_default();
    let rustflags = env("CARGO_ENCODED_RUSTFLAGS")
        .unwrap_or_default()
        .replace('\u{1f}', " ");
    let mut stamp = match resolve::profile_from_out_dir(std::path::Path::new(&out_dir)) {
        Some(name) => {
            for variable in resolve::watched_variables(&manifest, &name, &env) {
                println!("cargo:rerun-if-env-changed={variable}");
            }
            match resolve::resolve(&manifest, &name, &env) {
                Ok(settings) => resolve::stamp(&settings, &observed, &rustflags),
                Err(error) => format!("profile={name}; unresolved: {error}; opt-level={observed}"),
            }
        }
        None => format!("profile=unknown; opt-level={observed}"),
    };
    // A build with the narrow harness shape set says so, so `tools/bench-job` can refuse it for
    // publication (#1574). A full build's stamp is unchanged.
    if env("CARGO_FEATURE_M34_NARROW_SHAPES").is_some() {
        stamp.push_str("; shape-set=m34-narrow");
    }
    println!("cargo:rustc-env=ZEEBRA_BUILD_PROFILE={stamp}");

    // Apple debug builds link with the toolchain's bundled lld, because ld-prime asserts on the lib
    // test harness's compact unwind table (#2601). Without lld they fall back to ld-prime with
    // `-Wl,-x`, which keeps the harness under the size where dyld aborts it (#2563). Release builds
    // and other targets get nothing, and Linux does not run `rustc --print sysroot`. A
    // `rustc-link-arg` reaches only this package's binaries, tests and examples, never a consumer.
    let apple = env("CARGO_CFG_TARGET_VENDOR").as_deref() == Some("apple");
    let lld = env("HOST").filter(|_| apple).and_then(|host| {
        let rustc = env("RUSTC")?;
        let output = std::process::Command::new(rustc)
            .args(["--print", "sysroot"])
            .output()
            .ok()?;
        let sysroot = String::from_utf8(output.stdout).ok()?;
        let dir = link::lld_dir(std::path::Path::new(sysroot.trim()), &host);
        dir.join("ld64.lld").is_file().then_some(dir)
    });
    for arg in link::link_args(&env, lld.as_deref()) {
        println!("cargo:rustc-link-arg={arg}");
    }
}
