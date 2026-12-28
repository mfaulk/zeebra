//! Cyclic products of a fixed power-of-two size, with an operand's transform kept for reuse (#2567).
//!
//! `a * b mod (x^n - 1)`, as `n` coefficients. Newton division asks for products only some of
//! whose coefficients it needs, and a cyclic product of the right size computes exactly those: the
//! coefficients that wrap round land on ones it already knows or does not need. Newton division
//! also multiplies one operand by two others in turn, so [`Cyclic::prepare`] transforms an operand
//! once and [`Cyclic::product`] takes it prepared.
//!
//! Two routes, the two `poly::univariate::product` has. In the field when its two-adicity hosts
//! `n` points, one forward transform per prepared operand and one inverse per product. Otherwise
//! through the auxiliary primes of the multi-modular product, where a prepared operand is its
//! coefficients folded modulo `x^n - 1` and each product transforms both again.

use crate::{
    fft::{
        blocked::{transform_blocked, Finish, Packed, Plan},
        domain::FFTDomain,
        fft_multiplication_crossover,
        interpolate::reverse_tail_and_scale,
        multimodular::{
            auxiliary_prime_count, cyclic_multimodular, small_primes_are_packed, MAX_LOG_POINTS,
        },
        multiply::{small_primes_fill, word_primes_crossover},
        parallel::{team, transform_in_place_with},
    },
    FiniteField,
};

/// How a [`Cyclic`] multiplies.
enum Route<F: FiniteField> {
    InField(FFTDomain<F>),
    Multimodular,
}

/// Cyclic products of `size` points on up to `workers` threads.
pub(crate) struct Cyclic<F: FiniteField> {
    route: Route<F>,
    size: usize,
    workers: usize,
}

/// An operand of a [`Cyclic`] product, transformed or folded once for any number of products.
pub(crate) struct Prepared<F>(Vec<F>);

impl<F: FiniteField> Cyclic<F> {
    /// Cyclic products of `size` points, a power of two, where a transform beats Karatsuba on a
    /// product of that many points: from [`fft_multiplication_crossover`] in the field, and from
    /// [`word_primes_crossover`] through the auxiliary primes for a word-size prime field whose
    /// two-adicity is too low. `None` below those, and for a field with neither route.
    pub(crate) fn past_crossover(size: usize, workers: usize) -> Option<Self> {
        assert!(size.is_power_of_two(), "a cyclic product of {size} points");
        Self::for_points(size, workers)
    }

    /// Cyclic products on `points.next_power_of_two()` points for a product that needs `points` of
    /// them, where a transform beats the truncated product: [`Self::past_crossover`]'s rule, and
    /// below the 64-bit primes' crossover the 31-bit primes' where they run and `points` fills
    /// enough of the size ([`small_primes_fill`], #2578).
    pub(crate) fn for_points(points: usize, workers: usize) -> Option<Self> {
        let size = points.next_power_of_two();
        if size < fft_multiplication_crossover::<F>() as usize {
            return None;
        }
        let log_size = size.trailing_zeros();
        let route = if let Some(root) = F::transform_root_of_unity(log_size) {
            // The hook promises a root of order exactly `size`, which is all the domain checks.
            Route::InField(FFTDomain::from_generator(root, size))
        } else {
            let p_minus_one = (-F::one()).word_residue()?;
            let past = size >= word_primes_crossover::<F>() as usize
                || (small_primes_are_packed() && small_primes_fill::<F>(points, size));
            if !past
                || log_size > MAX_LOG_POINTS
                || auxiliary_prime_count(p_minus_one, size).is_none()
            {
                return None;
            }
            Route::Multimodular
        };
        Some(Self {
            route,
            size,
            workers: workers.max(1),
        })
    }

    /// The number of points.
    pub(crate) fn size(&self) -> usize {
        self.size
    }

    /// Whether the products go through the auxiliary primes.
    pub(crate) fn is_multimodular(&self) -> bool {
        matches!(self.route, Route::Multimodular)
    }

    /// `c` ready for [`Self::product`]: its values on the domain in the field, its coefficients
    /// modulo `x^size - 1` through the auxiliary primes.
    pub(crate) fn prepare(&self, c: &[F]) -> Prepared<F> {
        let mut values = vec![F::zero(); self.size];
        let (head, tail) = c.split_at(c.len().min(self.size));
        values[..head.len()].copy_from_slice(head);
        for (i, x) in tail.iter().enumerate() {
            values[i % self.size] += *x;
        }
        if let Route::InField(domain) = &self.route {
            transform_in_place_with(&mut values, domain.powers(), self.workers);
        }
        Prepared(values)
    }

    /// `a * b mod (x^size - 1)`, as `size` coefficients.
    pub(crate) fn product(&self, a: &Prepared<F>, b: &Prepared<F>) -> Vec<F> {
        match &self.route {
            Route::InField(domain) => {
                let mut values: Vec<F> = a.0.iter().zip(&b.0).map(|(x, y)| *x * *y).collect();
                let scale = F::new(self.size as u64).inverse();
                let members = team::<F>(self.size, self.workers);
                if members == 1 {
                    transform_in_place_with(&mut values, domain.powers(), 1);
                    reverse_tail_and_scale(&mut values, scale);
                } else {
                    let plan = Plan::new::<F>(self.size, members);
                    let finish = Finish::ReverseAndScale(scale);
                    transform_blocked(&mut values, domain.powers(), plan, &Packed, finish);
                }
                values
            }
            Route::Multimodular => {
                cyclic_multimodular(&a.0, &b.0, self.size.trailing_zeros(), self.workers)
                    .expect("the prime count was checked when the route was chosen")
            }
        }
    }

    /// `a * b mod (x^size - 1)` for two operands used once.
    pub(crate) fn multiply(&self, a: &[F], b: &[F]) -> Vec<F> {
        self.product(&self.prepare(a), &self.prepare(b))
    }
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::Cyclic;
    use crate::{
        fft::{fft_multiplication_crossover, multimodular_multiplication_crossover},
        fields::{
            Gf256, KoalaBear, Zp18446744069414584321 as Goldilocks,
            Zp18446744073709551557 as P64m59,
        },
        poly::multiply_dense,
        FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
    };

    /// The Karatsuba product folded modulo `x^n - 1`.
    fn folded<F: FiniteField>(a: &[F], b: &[F], n: usize) -> Vec<F> {
        let mut out = vec![F::zero(); n];
        let product = multiply_dense(&UnivariatePolynomial::new(a), &UnivariatePolynomial::new(b));
        for (i, c) in product.coefficients().iter().copied().enumerate() {
            out[i % n] += c;
        }
        out
    }

    /// Operands shorter than, equal to and longer than the size, prepared once and reused, on 1
    /// and 4 workers, agree with the folded Karatsuba product, on both routes.
    fn agrees<F: KnownOrder>(seed: u64, size: usize) {
        let mut rng = StdRng::seed_from_u64(seed);
        let a: Vec<F> = (0..size + 7).map(|_| F::random(&mut rng)).collect();
        let cases: Vec<(Vec<F>, Vec<F>)> = [1, size / 2, size, size + 3, 2 * size + 1]
            .into_iter()
            .map(|len| {
                let b: Vec<F> = (0..len).map(|_| F::random(&mut rng)).collect();
                let expected = folded(&a, &b, size);
                (b, expected)
            })
            .collect();
        for workers in [1, 4] {
            let cyclic = Cyclic::<F>::past_crossover(size, workers)
                .unwrap_or_else(|| panic!("a route at {size} points"));
            assert_eq!(cyclic.size(), size);
            let prepared = cyclic.prepare(&a);
            for (b, expected) in &cases {
                assert_eq!(&cyclic.product(&prepared, &cyclic.prepare(b)), expected);
                assert_eq!(&cyclic.multiply(b, &a), expected);
            }
        }
    }

    #[test]
    fn test_the_cyclic_product_agrees_with_the_folded_linear_product() {
        let at = |c: u32| (c as usize).next_power_of_two();
        agrees::<Goldilocks>(1, at(fft_multiplication_crossover::<Goldilocks>()));
        agrees::<KoalaBear>(2, at(fft_multiplication_crossover::<KoalaBear>()));
        // `2^64 - 59` has two-adicity 2: the auxiliary primes serve it.
        agrees::<P64m59>(3, 4096);
    }

    /// Below the crossovers, and over a field with neither route, there is no cyclic product.
    #[test]
    fn test_no_route_below_the_crossover_or_without_a_transform() {
        let below = (fft_multiplication_crossover::<Goldilocks>() as usize / 2).next_power_of_two();
        assert!(Cyclic::<Goldilocks>::past_crossover(below, 1).is_none());
        let below =
            (multimodular_multiplication_crossover::<P64m59>() as usize / 2).next_power_of_two();
        assert!(Cyclic::<P64m59>::past_crossover(below, 1).is_none());
        assert!(Cyclic::<Gf256>::past_crossover(1 << 12, 1).is_none());
    }
}
