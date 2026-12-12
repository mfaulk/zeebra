//! What the signature engine hands the stage heartbeat at a stage boundary (#1907).

use super::Engine;
use crate::{
    grobner::stage_heartbeat::{publish, Beat},
    FiniteField,
};

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    /// Publishes the clocks so far as `stage` begins. One atomic load without a heartbeat.
    #[inline]
    pub(super) fn beat(&self, stage: &'static str, degree: u64) {
        publish(|| {
            let s = &*self.stats;
            Beat {
                engine: "signature",
                stage,
                counts: vec![
                    ("batches", s.batches as u64),
                    ("degree", degree),
                    ("basis_elements", self.basis.len() as u64),
                    ("pending", self.pending as u64),
                    ("targets", s.targets as u64),
                ],
                stages: vec![
                    ("symbolic_ns", s.symbolic),
                    ("elimination_ns", s.elimination),
                    ("interreduction_ns", s.interreduction),
                ],
                remainder: Some(s.signature_stages()),
            }
        });
    }
}
