# oeis-a173774: Zhi-Wei Sun's Prime-Power Cubic-Binomial Supercongruence

Lean 4 formalization proving Zhi-Wei Sun's prime-power supercongruence for
`S(N) = sum_{k=0}^{N} (21*k + 8) * choose(2*k, k)^3` (Conjecture 1.3 eq. (1.18)
in *Sci. China Math.* 54 (2011), 2509-2535; Conjecture A2(i) in
`arXiv:0911.5665`; Conjecture 21(iii) in *Nanjing Univ. J. Math. Biquarterly*
36 (2019), no. 1, 1-99; and [OEIS A173774](https://oeis.org/A173774)): for every
prime `p` and every integer `a >= 1` with `p^a == 1 (mod 3)`,

```text
sum_{k=0}^{floor(2*p^a/3)} (21*k + 8) * choose(2*k, k)^3 == 8 * p^a  (mod p^{a + 5 + (-1)^p}).
```

## Main Results

All definitions and theorems live in `OeisA173774.lean` under namespace
`OeisA173774` and rely solely on `Mathlib.NumberTheory.Bernoulli` and the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sun's prime-power supercongruence, two-term 2-adic refinement, and
  sharpness** (`sun_supercongruence`, `sun_supercongruence_odd`,
  `sun_supercongruence_two`, `sun_supercongruence_two_next_term`,
  `sun_supercongruence_two_sharp`, `sun_supercongruence_odd_sharp`): proves the
  conjecture across all three regimes (`p == 1 (mod 3)` for all `a >= 1`, odd
  `p == 2 (mod 3)` for even `a = 2b`, and `p = 2` for even `a = 2b`), including
  the sharper congruence `S(floor(2*2^{2b}/3)) == 8*2^{2b} + 2^{2b + 6}
  (mod 2^{2b + 7})` proving exactness of `2^{a + 6}` for every `a = 2b >= 2`,
  and odd-prime sharpness at `(7, 1)` and `(5, 2)`.
- **Quadratic second-difference Chu-Vandermonde decomposition**
  (`second_difference_identity`, `alternating_binomial_sum_eq_quotient`,
  `andersen_factorization`, `oeisA173774_eq_four_mul_centralBinom_mul_quotient`):
  includes a self-contained WZ proof of Kasper Andersen's February 11, 2010
  background factorization `a(n) = 4 * choose(2*n, n) * b(n)` with
  `b(n) = sum_{k<n} choose(n - 1 + k, k)^2` (OEIS A112029) and proves the exact
  quadratic second-difference identity for `3 * b(2*M + 1)`.
- **Companion `(p - 1)/3` supercongruences and universal lifting**
  (`cubic_binomial_sum_identity`, `zeilberger_polynomial_deformation`,
  `zeilberger_third_supercongruence`, `sun_full_block_supercongruence`,
  `au_harmonic_third_supercongruence`,
  `au_harmonic_third_bernoulli_supercongruence`,
  `sun_lifting_supercongruence`): proves a one-parameter polynomial deformation
  of the Zeilberger series, the `(p - 1)/3` Zeilberger supercongruence modulo
  `p^2`, the full-block supercongruence modulo `p^5` for `p >= 5`, the
  `(p - 1)/3` harmonic-Bernoulli supercongruence modulo `p`, and
  `S(J*p + (2*p - 2)/3) == p * S(J) (mod p^5)` for all `J >= 0` when
  `p == 1 (mod 3)`.
- **Elementary parity companion** (`quotient_odd_iff_isPowTwo`): records the
  OEIS A173774 characterization that `b(n)` is odd if and only if `n = 2^r`
  (`n >= 1`).

## Repository Layout

- `OeisA173774.lean` -- complete Lean 4 formalization (8 definitions, 18
  exported theorems, zero `sorry`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution
  pair and configuration for independent kernel and `comparator` verification.
- `paper/oeis_a173774.tex`, `paper/oeis_a173774.pdf` -- companion AMS paper
  with line-anchored declaration tables.
- `formalization.yaml` -- Palomar v0.4 metadata record (formatted for
  <https://submit.palomar-registry.org/>).

## Building and Verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## License

Licensed under Apache-2.0 (`LICENSE`).
