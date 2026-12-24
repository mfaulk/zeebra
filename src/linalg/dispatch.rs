//! Kernel selection for Gröbner batches. The engines supply their own work and memory gates.

use super::{
    concurrent,
    lane::{wide::WideLane, Lane, MAX_LANE31_PRIME, MAX_LANE_PRIME, MIN_LANE64_PRIME},
    Backend,
};
use crate::{fields::WordRepresentation, FiniteField};

/// Which delayed-reduction kernels a pass permits.
#[derive(Clone, Copy, Debug, Default)]
pub struct LaneOptions {
    pub small: bool,
    pub prime31: bool,
    pub prime64: bool,
}

impl LaneOptions {
    pub const SMALL: Self = Self::new(true, false, false);
    pub const PRIME31: Self = Self::new(false, true, false);
    pub const PRIME64: Self = Self::new(false, false, true);
    pub const ALL: Self = Self::new(true, true, true);

    pub const fn new(small: bool, prime31: bool, prime64: bool) -> Self {
        Self {
            small,
            prime31,
            prime64,
        }
    }

    /// The field's lane, if permitted, without constructing an unused lane.
    pub fn select<F: FiniteField>(self) -> Option<Lane<F>> {
        match select::<F>(
            Backend::Adaptive,
            Request {
                lanes: self,
                ..Request::default()
            },
        ) {
            Kernel::Lane(lane) => Some(lane),
            _ => None,
        }
    }

    fn for_field<F: FiniteField>(self) -> Option<Lane<F>> {
        if !(self.small || self.prime31 || self.prime64) {
            return None;
        }
        match F::word_representation()? {
            WordRepresentation::U32 {
                modulus,
                small,
                raw,
                element,
                canonical,
            } => {
                if modulus <= MAX_LANE_PRIME {
                    (self.small && small)
                        .then(|| Lane::new(modulus, raw, element, canonical))
                        .flatten()
                } else if self.prime31 && modulus <= MAX_LANE31_PRIME {
                    Lane::new_31(modulus, raw, element, canonical).map(Lane::with_field_maps)
                } else {
                    None
                }
            }
            WordRepresentation::U64 {
                modulus,
                raw,
                element,
                canonical,
                fold,
            } if self.prime64 && modulus >= MIN_LANE64_PRIME => {
                Lane::new_64(modulus, raw, element, canonical, fold)
            }
            WordRepresentation::U64 { .. } => None,
        }
    }
}

/// The routes a caller permits after applying its batch policy.
#[derive(Clone, Copy, Debug, Default)]
pub struct Request {
    pub lanes: LaneOptions,
    /// #1817: permit the 9-limb lane where the field is offered one ([`WideLane::offered`]).
    pub wide: bool,
    pub packed: bool,
    pub concurrent: bool,
}

/// Selected kernel. Packed and worker kernels can still decline once they inspect the rows.
pub enum Kernel<F: FiniteField> {
    Packed,
    Concurrent(concurrent::Dispatch<F>),
    Lane(Lane<F>),
    /// #1817: the 9-limb lane, which no field with a word lane has.
    Wide(WideLane<F>),
    Field(Backend),
}

/// Choose a kernel for the pass. Callers can retry with a declined route disabled.
///
/// A packed pass still has to verify that its coefficients belong to the two-element subfield.
pub fn select<F: FiniteField>(backend: Backend, request: Request) -> Kernel<F> {
    if request.packed && characteristic_two::<F>() {
        return Kernel::Packed;
    }
    if backend == Backend::Adaptive {
        if request.concurrent {
            if let Some(dispatch) = concurrent::Dispatch::for_field() {
                return Kernel::Concurrent(dispatch);
            }
        }
        if let Some(lane) = request.lanes.for_field() {
            return Kernel::Lane(lane);
        }
        if let Some(lane) = request.wide.then(WideLane::offered).flatten() {
            return Kernel::Wide(lane);
        }
    }
    Kernel::Field(backend)
}

pub(crate) fn characteristic_two<F: FiniteField>() -> bool {
    (F::ONE + F::ONE).is_zero()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Bn254Fr, Gf13Pow4, Mersenne31, Proth68Fr, Secp256k1Fq, Zp2};

    // #1817: the 9-limb lane is selected only on request, under the adaptive backend, for a field
    // it is offered to; a word lane's field never takes it.
    #[test]
    fn selects_the_wide_lane_on_request_where_it_is_offered() {
        let wide = Request {
            lanes: LaneOptions::ALL,
            wide: true,
            ..Request::default()
        };
        assert!(matches!(
            select::<Bn254Fr>(Backend::Adaptive, wide),
            Kernel::Wide(_)
        ));
        let unasked = Request {
            wide: false,
            ..wide
        };
        assert!(matches!(
            select::<Bn254Fr>(Backend::Adaptive, unasked),
            Kernel::Field(Backend::Adaptive)
        ));
        assert!(matches!(
            select::<Bn254Fr>(Backend::Sparse, wide),
            Kernel::Field(Backend::Sparse)
        ));
        assert!(matches!(
            select::<Proth68Fr>(Backend::Adaptive, wide),
            Kernel::Field(Backend::Adaptive)
        ));
        assert!(matches!(
            select::<Secp256k1Fq>(Backend::Adaptive, wide),
            Kernel::Field(Backend::Adaptive)
        ));
        assert!(matches!(
            select::<Mersenne31>(Backend::Adaptive, wide),
            Kernel::Lane(_)
        ));
        assert!(LaneOptions::ALL.select::<Bn254Fr>().is_none());
    }

    #[test]
    fn selects_in_precedence_order_and_preserves_the_field_backend() {
        let request = Request {
            lanes: LaneOptions::ALL,
            wide: false,
            packed: true,
            concurrent: true,
        };
        assert!(matches!(
            select::<Zp2>(Backend::Adaptive, request),
            Kernel::Packed
        ));
        assert!(matches!(
            select::<Mersenne31>(Backend::Adaptive, request),
            Kernel::Concurrent(_)
        ));
        let serial = Request {
            concurrent: false,
            ..request
        };
        assert!(matches!(
            select::<Mersenne31>(Backend::Adaptive, serial),
            Kernel::Lane(_)
        ));
        assert!(matches!(
            select::<Mersenne31>(Backend::Sparse, request),
            Kernel::Field(Backend::Sparse)
        ));
        assert!(matches!(
            select::<Gf13Pow4>(Backend::Adaptive, request),
            Kernel::Field(Backend::Adaptive)
        ));
    }
}
