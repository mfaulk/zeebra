// The link arguments `build.rs` gives this package's own executables on Apple targets.
//
// Shared by `build.rs` (through `#[path]`) and the library's tests, like `resolve.rs`.

use std::path::{Path, PathBuf};

/// The arguments for one link, from the build script's environment and the directory holding the
/// toolchain's `ld64.lld`, if it has one. Empty except for a `debug`-profile build for an Apple
/// target.
///
/// Xcode's linker (ld-prime) asserts on the lib test harness's compact unwind table ("compressed
/// function offset doesn't fit in 24 bits", #2601), so on an Apple host the debug profile links
/// with the `rust-lld` that rustup ships beside rustc. `-fuse-ld=lld` makes clang look for
/// `ld64.lld`, and `-B` points it at the toolchain's wrapper. A cross build from another host
/// keeps whatever linker it configured.
///
/// A debug-info build that stays on the system linker gets `-Wl,-x` instead, which keeps the
/// harness under the size where dyld aborts it (#2563) and keeps ld64's debug map. lld writes
/// debug-map entries only for the symbols it keeps, so with lld `-x` would cost backtraces their
/// function names; its harness is about the size ld64's is with `-x`.
pub fn link_args(env: &dyn Fn(&str) -> Option<String>, lld: Option<&Path>) -> Vec<String> {
    let apple_debug = env("CARGO_CFG_TARGET_VENDOR").as_deref() == Some("apple")
        && env("PROFILE").as_deref() == Some("debug");
    if !apple_debug {
        return Vec::new();
    }
    let apple_host = env("HOST").is_some_and(|host| host.ends_with("-apple-darwin"));
    if let (true, Some(dir)) = (apple_host, lld) {
        return vec!["-fuse-ld=lld".to_string(), format!("-B{}", dir.display())];
    }
    if env("DEBUG").as_deref() == Some("true") {
        return vec!["-Wl,-x".to_string()];
    }
    Vec::new()
}

/// Where a rustup toolchain keeps the `ld64.lld` wrapper around its bundled `rust-lld`.
pub fn lld_dir(sysroot: &Path, host: &str) -> PathBuf {
    sysroot
        .join("lib")
        .join("rustlib")
        .join(host)
        .join("bin")
        .join("gcc-ld")
}
