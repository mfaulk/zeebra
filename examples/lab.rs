//! Every measurement harness under `examples/` in one binary, so a development session links once.
//!
//! ```sh
//! cargo build --release --example lab
//! target/release/examples/lab --list
//! target/release/examples/lab f4_profile <its usual arguments>
//! ```
//!
//! A harness joins by declaring `pub fn main`; `build.rs` finds it, and nothing else lists it.
//! The lab re-executes itself with `argv[0]` set to the harness name, so a harness reads the same
//! arguments here as it does standalone. A symlink named after a harness works the same way.
//!
//! Code layout differs from the standalone example's, so a published figure still comes from the
//! standalone build. See `docs/guide/benchmarking.md`.

// Several harnesses include the same `support/` file, each as its own module.
#![allow(clippy::duplicate_mod)]

use std::ffi::OsString;
use std::path::Path;
use std::process::{ExitCode, Termination};

type Run = fn() -> ExitCode;

fn report<T: Termination>(main: fn() -> T) -> ExitCode {
    main().report()
}

include!(concat!(env!("OUT_DIR"), "/lab_registry.rs"));

fn harness(name: &OsString) -> Option<Run> {
    let name = Path::new(name).file_name()?.to_str()?;
    HARNESSES
        .iter()
        .find(|(known, _)| *known == name)
        .map(|(_, run)| *run)
}

#[cfg(unix)]
fn reexecute_as(name: &OsString, rest: std::env::ArgsOs) -> ExitCode {
    use std::os::unix::process::CommandExt;
    let error = match std::env::current_exe() {
        Ok(lab) => std::process::Command::new(lab).arg0(name).args(rest).exec(),
        Err(error) => error,
    };
    eprintln!(
        "lab: cannot re-execute as {}: {error}",
        name.to_string_lossy()
    );
    ExitCode::FAILURE
}

#[cfg(not(unix))]
fn reexecute_as(name: &OsString, _rest: std::env::ArgsOs) -> ExitCode {
    eprintln!(
        "lab: dispatch by argument needs Unix; build `--example {}` instead",
        name.to_string_lossy()
    );
    ExitCode::FAILURE
}

fn main() -> ExitCode {
    let mut args = std::env::args_os();
    if let Some(run) = args.next().as_ref().and_then(harness) {
        return run();
    }
    match args.next() {
        Some(name) if harness(&name).is_some() => reexecute_as(&name, args),
        Some(flag) if flag == "--list" => {
            for (name, _) in HARNESSES {
                println!("{name}");
            }
            ExitCode::SUCCESS
        }
        other => {
            if let Some(unknown) = other {
                eprintln!("lab: no harness named {}", unknown.to_string_lossy());
            }
            eprintln!("usage: lab <harness> [arguments...] | lab --list");
            ExitCode::from(2)
        }
    }
}
