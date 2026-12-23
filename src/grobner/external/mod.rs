//! Subprocess algebra comparands with explicit capabilities, supervised limits and checked identity.
//!
//! GPL engines run only in separate processes; none is linked into the MIT library. Adapters
//! distinguish unsupported inputs, resource stops and failures from timing evidence. See
//! `docs/research/external-comparison-protocol.md` and `external-provenance-policy.md`.

#[cfg(feature = "external-runners")]
mod binary;
#[cfg(feature = "external-runners")]
pub mod board;
#[cfg(feature = "external-runners")]
pub mod contract;
#[cfg(all(test, feature = "external-runners"))]
mod coprime_tests;
#[cfg(feature = "external-runners")]
pub mod corpus;
#[cfg(test)]
mod corpus_contracts;
#[cfg(feature = "external-runners")]
pub mod giac;
#[cfg(feature = "external-runners")]
pub mod grobx;
#[cfg(feature = "external-runners")]
pub mod groebner_jl;
#[cfg(feature = "external-runners")]
pub mod groebner_rs;
#[cfg(feature = "external-runners")]
pub mod m4gb;
#[cfg(feature = "external-runners")]
pub mod msolve;
#[cfg(feature = "external-runners")]
pub mod openf4;
pub mod process;
#[cfg(feature = "external-runners")]
pub mod public_corpus;
#[cfg(feature = "external-runners")]
pub mod sagebrush;
#[cfg(feature = "external-runners")]
pub mod singular;
#[cfg(feature = "external-runners")]
pub mod sylvester;
#[cfg(feature = "external-runners")]
pub mod tier_arm;
#[cfg(feature = "external-runners")]
pub mod zeebra;
#[cfg(feature = "external-runners")]
pub mod zeebra_cli;

#[cfg(feature = "external-runners")]
pub use board::{
    BoardError, CompetitiveBoard, CompetitiveRecord, EngineRatio, Outcome, Speedup,
    COMPETITIVE_HISTORY_CONTRACT,
};
#[cfg(feature = "external-runners")]
pub use contract::{
    order_from_tag, order_tag, Answer, Disagreement, ExternalSolver, FieldSpec, Instance,
    Invariants, LimitStop, Limits, Measurement, NotComparable, RunFailure, RunReport, RunStatus,
    Support, Task, ToolVersion, Unsupported, Verification,
};
#[cfg(feature = "external-runners")]
pub use corpus::{
    cyclic_instance, instance, katsura_instance, CorpusEntry, Rung, ALTERNATE_CHARACTERISTIC,
    GENERATED_CHARACTERISTICS, REFERENCE_CHARACTERISTIC,
};
#[cfg(feature = "external-runners")]
pub use giac::GiacSolver;
#[cfg(feature = "external-runners")]
pub use grobx::GrobxSolver;
#[cfg(feature = "external-runners")]
pub use groebner_jl::GroebnerJlSolver;
#[cfg(feature = "external-runners")]
pub use groebner_rs::GroebnerRsSolver;
#[cfg(feature = "external-runners")]
pub use m4gb::{M4gbCounters, M4gbSolver};
#[cfg(feature = "external-runners")]
pub use msolve::MsolveSolver;
#[cfg(feature = "external-runners")]
pub use openf4::OpenF4Solver;
pub use process::{
    read_output, CpuBasis, Invocation, ProcessMeasurement, RssBasis, RssPolicy, SpawnError,
    Supervisor,
};
#[cfg(feature = "external-runners")]
pub use sagebrush::SagebrushSolver;
#[cfg(feature = "external-runners")]
pub use singular::SingularSolver;
#[cfg(feature = "external-runners")]
pub use sylvester::SylvesterSolver;
#[cfg(feature = "external-runners")]
pub use zeebra::ZeebraSolver;
#[cfg(feature = "external-runners")]
pub use zeebra_cli::ZeebraCliSolver;

/// The absolute path of `true`, a binary that exists on every host and does nothing.
///
/// Tests that need a present binary resolve it through `PATH`: it is `/bin/true` on Linux and
/// `/usr/bin/true` on macOS, so a hardcoded path fails on one of them (#1719).
#[cfg(all(test, feature = "external-runners"))]
pub(crate) fn true_binary() -> String {
    let path = std::env::var_os("PATH").expect("PATH is set");
    std::env::split_paths(&path)
        .map(|dir| dir.join("true"))
        .find(|candidate| candidate.is_file())
        .expect("`true` is on PATH")
        .to_str()
        .expect("a UTF-8 path")
        .to_owned()
}
