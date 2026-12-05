module

public import Mathlib.NumberTheory.Bernoulli

/-!
# Proof of a Prime-Power Cubic-Binomial Supercongruence of Zhi-Wei Sun (OEIS A173774)

In 2010 Zhi-Wei Sun introduced the sequence OEIS A173774, defined for `n ≥ 1` as the arithmetic
mean `a(n) = (1 / n) * ∑_{k = 0}^{n - 1} (21 * k + 8) * Nat.choose (2 * k) k ^ 3`, and conjectured
(Conjecture 1.3, equation (1.18), *Sci. China Math.* 54 (2011), 2509--2535; Conjecture A2(i) in
arXiv:0911.5665; Conjecture 21(iii), *Nanjing Univ. J. Math. Biquarterly* 36 (2019), 1--99) that
for every prime `p` and every positive integer `a` with `p ^ a ≡ 1 (mod 3)`,
`∑_{k = 0}^{⌊2 * p ^ a / 3⌋} (21 * k + 8) * Nat.choose (2 * k) k ^ 3 ≡ 8 * p ^ a` modulo
`p ^ (a + 5 + (-1) ^ p)`.

This module gives an unconditional, self-contained proof of Sun's prime-power supercongruence
across all three regimes (`p = 2` with even `a ≥ 2`, odd `p ≡ 1 (mod 3)` with all `a ≥ 1`, and
odd `p ≡ 2 (mod 3)` with even `a ≥ 2`) via an exact second-difference Chu-Vandermonde identity
for Kasper Andersen's quotient `b(n) = ∑_{k = 0}^{n - 1} Nat.choose (n - 1 + k) k ^ 2` (2010).
We further establish:
* the unconditional `2`-adic next-term refinement modulo `2 ^ (2 * b + 7)` and exact sharpness
  `v_2(LHS - 8 * 2 ^ (2 * b)) = 2 * b + 6` for every `b ≥ 1`, together with sharpness in both
  odd residue classes modulo `3`;
* a symmetric cubic-binomial reduction and an exact one-parameter polynomial deformation of
  Doron Zeilberger's `ζ(2)` series, yielding the `(p - 1) / 3` supercongruences
  `∑_{r = 1}^{(p - 1) / 3} (21 * r - 8) / (r ^ 3 * Nat.choose (2 * r) r ^ 3) ≡ 0 (mod p ^ 2)`
  and its harmonic companion congruent to `H_{p - 1}^{(2)} / (2 * p) ≡ B_{p - 3} / 3 (mod p)`,
  as well as the universal lifting congruence `S(J * p + (2 * p - 2) / 3) ≡ p * S(J) (mod p ^ 5)`
  for every prime `p ≡ 1 (mod 3)` and every `J : ℕ`;
* the elementary parity characterization from OEIS A173774 that `b(n)` is odd if and only if `n`
  is a power of two (`n ≥ 1`).
-/

@[expose] public section

namespace OeisA173774

/-! ### Public definitions -/

/-- The truncated cubic-binomial sum `S(N) = ∑_{k = 0}^N (21 * k + 8) * binom(2 * k, k) ^ 3`. -/
def sunCubicSum (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 0 N, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3

/-- The sequence OEIS A173774 (`n ≥ 1`): the arithmetic mean of `(21 * k + 8) * binom(2 * k, k)^3`
for `0 ≤ k < n`. -/
def oeisA173774 (n : ℕ) : ℤ :=
  (∑ k ∈ Finset.range n, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) / (n : ℤ)

/-- Kasper Andersen's quotient sequence `b(n) = ∑_{k = 0}^{n - 1} binom(n - 1 + k, k) ^ 2`,
equal to `a(n) / (4 * binom(2 * n, n))` and `A112029(n - 1)` for `n ≥ 1`. -/
def sunQuotient (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.choose (n - 1 + k) k ^ 2

/-- Generalized rational binomial coefficient `binom(x, k) = (∏_{j = 0}^{k - 1} (x - j)) / k!`. -/
def ratBinom (x : ℚ) (k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (x - (j : ℚ))) / (Nat.factorial k : ℚ)

/-- Generalized harmonic number `H_n^{(r)} = ∑_{k = 1}^n 1 / k ^ r` of order `r`. -/
def genHarmonic (r n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ r

/-- Congruence `x ≡ 0 (mod p ^ e)` in the `p`-adic localization `ℤ_{(p)}` of `ℚ`: the reduced
denominator of `x` is coprime to `p` and `(p : ℤ) ^ e` divides the reduced numerator of `x`. -/
def IsPadicZeroMod (p e : ℕ) (x : ℚ) : Prop :=
  Nat.Coprime p x.den ∧ (p : ℤ) ^ e ∣ x.num

/-- The `(p - 1) / 3` truncation of the Zeilberger and Amdeberhan-Zeilberger `ζ(2)` series:
`∑_{r = 1}^{(p - 1) / 3} (21 * r - 8) / (r ^ 3 * binom(2 * r, r) ^ 3)`. -/
def zeilbergerThirdSum (p : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 ((p - 1) / 3),
    (21 * (r : ℚ) - 8) / ((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)

/-- The `(p - 1) / 3` truncation of Kam Cheong Au's harmonic `ζ(3)` companion series:
`∑_{r = 1}^{(p - 1) / 3} ((21 * r - 8) * (H_{2r - 1} - H_{r - 1}) - 7 / 2) / (r^3 * C(2r, r)^3)`. -/
def auHarmonicThirdSum (p : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 ((p - 1) / 3),
    ((21 * (r : ℚ) - 8) * (genHarmonic 1 (2 * r - 1) - genHarmonic 1 (r - 1)) - 7 / 2) /
      ((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)

/-! ### Section 1: Andersen's factorization and the second-difference identity -/

private lemma sunCubicSum_eq_range (N : ℕ) :
    sunCubicSum N =
      ∑ k ∈ Finset.range (N + 1), (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3 := by
  unfold sunCubicSum
  rw [Nat.range_succ_eq_Icc_zero]

private lemma choose_two_mul_eq_two_mul (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) (n - 1) := by
  have h1 : n * Nat.choose (2 * n) n = 2 * n * Nat.choose (2 * n - 1) (n - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * n - 1) (n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - 1 + 1 = n by omega] at h
    linarith
  have h2 : n * Nat.choose (2 * n) n = n * (2 * Nat.choose (2 * n - 1) (n - 1)) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) h2

private lemma choose_central_step (n : ℕ) :
    ((n : ℤ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) =
      2 * (2 * (n : ℤ) + 1) * (Nat.choose (2 * n) n : ℤ) := by
  have h1 : (n + 1) * Nat.choose (2 * n + 2) (n + 1) =
      (2 * n + 2) * Nat.choose (2 * n + 1) n := by
    have h := Nat.add_one_mul_choose_eq (2 * n + 1) n; linarith
  have h2 : (n + 1) * Nat.choose (2 * n + 1) n = (2 * n + 1) * Nat.choose (2 * n) n := by
    have h := Nat.add_one_mul_choose_eq (2 * n) n
    have hs : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1), show 2 * n + 1 - n = n + 1 by omega]
    rw [hs] at h; linarith
  have h3 : (n + 1) * ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by
    have heq : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [heq, h1]
    calc
      (n + 1) * ((2 * n + 2) * Nat.choose (2 * n + 1) n)
          = 2 * (n + 1) * ((n + 1) * Nat.choose (2 * n + 1) n) := by ring
      _ = 2 * (n + 1) * ((2 * n + 1) * Nat.choose (2 * n) n) := by rw [h2]
      _ = (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by ring
  have h4 : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
      2 * (2 * n + 1) * Nat.choose (2 * n) n :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h3
  exact_mod_cast h4

private lemma choose_upper_step_int (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * (Nat.choose (n + k) k : ℤ) =
      ((n : ℤ) + (k : ℤ)) * (Nat.choose (n - 1 + k) k : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (n - 1 + k) (n - 1)
  have h1 : n - 1 + k + 1 = n + k := by omega
  have h2 : n - 1 + 1 = n := by omega
  rw [h1, h2] at h
  have hc1 : Nat.choose (n + k) n = Nat.choose (n + k) k := by
    rw [← Nat.choose_symm_add, add_comm]
  have hc2 : Nat.choose (n - 1 + k) (n - 1) = Nat.choose (n - 1 + k) k := by
    rw [← Nat.choose_symm_add, add_comm]
  rw [hc1, hc2] at h
  have hz : (n + k : ℤ) * (Nat.choose (n - 1 + k) k : ℤ) =
      (Nat.choose (n + k) k : ℤ) * (n : ℤ) := by exact_mod_cast h
  linarith

private lemma choose_lower_step_int (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n : ℤ) * (Nat.choose (n - 1 + k) (k - 1) : ℤ) =
      (k : ℤ) * (Nat.choose (n - 1 + k) k : ℤ) := by
  have h := Nat.choose_succ_right_eq (n - 1 + k) (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : n - 1 + k - (k - 1) = n := by omega
  rw [h1, h2] at h
  have hz : (Nat.choose (n - 1 + k) (k - 1) : ℤ) * (n : ℤ) =
      (Nat.choose (n - 1 + k) k : ℤ) * (k : ℤ) := by exact_mod_cast h.symm
  linarith

private def andersenCert (n k : ℕ) : ℤ :=
  if k = 0 then 0 else 4 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (Nat.choose (n - 1 + k) (k - 1) : ℤ) ^ 2

private lemma andersen_wz_step (n k : ℕ) (hn : 1 ≤ n) :
    8 * (2 * (n : ℤ) + 1) * (Nat.choose (n + k) k : ℤ) ^ 2 -
        4 * (n : ℤ) * (Nat.choose (n - 1 + k) k : ℤ) ^ 2 =
      andersenCert n (k + 1) - andersenCert n k := by
  have hn0 : (n : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  apply mul_left_cancel₀ hn0
  have hu := choose_upper_step_int n k hn
  have hcert1 : andersenCert n (k + 1) =
      4 * (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) * (Nat.choose (n + k) k : ℤ) ^ 2 := by
    unfold andersenCert
    rw [if_neg (Nat.succ_ne_zero k)]
    have heq : n - 1 + (k + 1) = n + k := by omega
    simp only [heq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [hcert1]
  by_cases hk : k = 0
  · subst hk
    have hcert0 : andersenCert n 0 = 0 := if_pos rfl
    rw [hcert0]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one]
    ring
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hcert0 : andersenCert n k =
        4 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (Nat.choose (n - 1 + k) (k - 1) : ℤ) ^ 2 :=
      if_neg hk
    have hl := choose_lower_step_int n k hn hk1
    rw [hcert0]
    set A : ℤ := (Nat.choose (n + k) k : ℤ)
    set B : ℤ := (Nat.choose (n - 1 + k) k : ℤ)
    set C : ℤ := (Nat.choose (n - 1 + k) (k - 1) : ℤ)
    have hu2 : (n : ℤ) ^ 2 * A ^ 2 = ((n : ℤ) + (k : ℤ)) ^ 2 * B ^ 2 := by
      calc
        (n : ℤ) ^ 2 * A ^ 2 = ((n : ℤ) * A) ^ 2 := by ring
        _ = (((n : ℤ) + (k : ℤ)) * B) ^ 2 := by rw [hu]
        _ = ((n : ℤ) + (k : ℤ)) ^ 2 * B ^ 2 := by ring
    have hl2 : (n : ℤ) ^ 2 * C ^ 2 = (k : ℤ) ^ 2 * B ^ 2 := by
      calc
        (n : ℤ) ^ 2 * C ^ 2 = ((n : ℤ) * C) ^ 2 := by ring
        _ = ((k : ℤ) * B) ^ 2 := by rw [hl]
        _ = (k : ℤ) ^ 2 * B ^ 2 := by ring
    calc
      (n : ℤ) ^ 2 * (8 * (2 * (n : ℤ) + 1) * A ^ 2 - 4 * (n : ℤ) * B ^ 2)
          = 8 * (2 * (n : ℤ) + 1) * ((n : ℤ) ^ 2 * A ^ 2) -
              4 * (n : ℤ) ^ 3 * B ^ 2 := by ring
      _ = (8 * (2 * (n : ℤ) + 1) * ((n : ℤ) + (k : ℤ)) ^ 2 - 4 * (n : ℤ) ^ 3) * B ^ 2 := by
          rw [hu2]; ring
      _ = (4 * (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) * ((n : ℤ) + (k : ℤ)) ^ 2 -
            4 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (k : ℤ) ^ 2) * B ^ 2 := by ring
      _ = 4 * (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) * ((n : ℤ) ^ 2 * A ^ 2) -
            4 * (3 * (n : ℤ) + 2 * (k : ℤ)) * ((n : ℤ) ^ 2 * C ^ 2) := by
          rw [hu2, hl2]; ring
      _ = (n : ℤ) ^ 2 * (4 * (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) * A ^ 2 -
            4 * (3 * (n : ℤ) + 2 * (k : ℤ)) * C ^ 2) := by ring

private lemma sunQuotient_recurrence (n : ℕ) (hn : 1 ≤ n) :
    8 * (2 * (n : ℤ) + 1) * (sunQuotient (n + 1) : ℤ) -
        4 * (n : ℤ) * (sunQuotient n : ℤ) =
      (21 * (n : ℤ) + 8) * (Nat.choose (2 * n) n : ℤ) ^ 2 := by
  have htel : ∑ k ∈ Finset.range n, (andersenCert n (k + 1) - andersenCert n k) =
      andersenCert n n - andersenCert n 0 := Finset.sum_range_sub (andersenCert n) n
  have hsum : ∑ k ∈ Finset.range n,
      (8 * (2 * (n : ℤ) + 1) * (Nat.choose (n + k) k : ℤ) ^ 2 -
        4 * (n : ℤ) * (Nat.choose (n - 1 + k) k : ℤ) ^ 2) =
      andersenCert n n := by
    rw [Finset.sum_congr rfl (fun k _ => andersen_wz_step n k hn), htel]
    have h0 : andersenCert n 0 = 0 := if_pos rfl
    rw [h0, sub_zero]
  have hqn1 : (sunQuotient (n + 1) : ℤ) =
      (∑ k ∈ Finset.range n, (Nat.choose (n + k) k : ℤ) ^ 2) +
        (Nat.choose (2 * n) n : ℤ) ^ 2 := by
    unfold sunQuotient
    rw [Nat.add_sub_cancel, Finset.sum_range_succ, two_mul]
    push_cast
    rfl
  have hqn : (sunQuotient n : ℤ) =
      ∑ k ∈ Finset.range n, (Nat.choose (n - 1 + k) k : ℤ) ^ 2 := by
    unfold sunQuotient
    push_cast
    rfl
  have hsplit : ∑ k ∈ Finset.range n,
      (8 * (2 * (n : ℤ) + 1) * (Nat.choose (n + k) k : ℤ) ^ 2 -
        4 * (n : ℤ) * (Nat.choose (n - 1 + k) k : ℤ) ^ 2) =
      8 * (2 * (n : ℤ) + 1) * (∑ k ∈ Finset.range n, (Nat.choose (n + k) k : ℤ) ^ 2) -
        4 * (n : ℤ) * (∑ k ∈ Finset.range n, (Nat.choose (n - 1 + k) k : ℤ) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit] at hsum
  have hcn : andersenCert n n = 5 * (n : ℤ) * (Nat.choose (2 * n) n : ℤ) ^ 2 := by
    unfold andersenCert
    rw [if_neg (by omega : n ≠ 0)]
    have heq : n - 1 + n = 2 * n - 1 := by omega
    rw [heq]
    have hc : (Nat.choose (2 * n) n : ℤ) = 2 * (Nat.choose (2 * n - 1) (n - 1) : ℤ) := by
      exact_mod_cast choose_two_mul_eq_two_mul n hn
    rw [hc]
    ring
  rw [hqn1, hqn]
  linarith

/-- Kasper Andersen's factorization (2010): for every `n : ℕ`,
`∑_{k = 0}^{n - 1} (21 * k + 8) * binom(2 * k, k)^3 = 4 * n * binom(2 * n, n) * b(n)`. -/
theorem andersen_factorization (n : ℕ) :
    (∑ k ∈ Finset.range n, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) =
      4 * (n : ℤ) * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · unfold sunQuotient
      norm_num
    · have hrec := sunQuotient_recurrence m hm
      have hcs := choose_central_step m
      push_cast
      calc
        4 * (m : ℤ) * (Nat.choose (2 * m) m : ℤ) * (sunQuotient m : ℤ) +
            (21 * (m : ℤ) + 8) * (Nat.choose (2 * m) m : ℤ) ^ 3
            = (Nat.choose (2 * m) m : ℤ) *
                (4 * (m : ℤ) * (sunQuotient m : ℤ) +
                  (21 * (m : ℤ) + 8) * (Nat.choose (2 * m) m : ℤ) ^ 2) := by ring
        _ = (Nat.choose (2 * m) m : ℤ) *
              (8 * (2 * (m : ℤ) + 1) * (sunQuotient (m + 1) : ℤ)) := by
            rw [← hrec]; ring
        _ = 4 * (2 * (2 * (m : ℤ) + 1) * (Nat.choose (2 * m) m : ℤ)) *
              (sunQuotient (m + 1) : ℤ) := by ring
        _ = 4 * ((m : ℤ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℤ) *
              (sunQuotient (m + 1) : ℤ) := by rw [← hcs]; ring

/-- Closed form of OEIS A173774 (`n ≥ 1`): `a(n) = 4 * binom(2 * n, n) * b(n)`. -/
theorem oeisA173774_eq_four_mul_centralBinom_mul_quotient (n : ℕ) (hn : 1 ≤ n) :
    oeisA173774 n = 4 * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) := by
  unfold oeisA173774
  rw [andersen_factorization]
  have hne : (n : ℤ) ≠ 0 := by omega
  have heq : 4 * (n : ℤ) * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) =
      (n : ℤ) * (4 * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ)) := by ring
  rw [heq, Int.mul_ediv_cancel_left _ hne]

private lemma ratBinom_zero (x : ℚ) : ratBinom x 0 = 1 := by
  simp only [ratBinom, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
    div_one]

private lemma ratBinom_succ (x : ℚ) (k : ℕ) :
    ratBinom x (k + 1) = ratBinom x k * (x - (k : ℚ)) / ((k : ℚ) + 1) := by
  unfold ratBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_mul_eq_mul_div, div_div, mul_comm ((k : ℚ) + 1)]

private lemma ratBinom_pascal (x : ℚ) (k : ℕ) :
    ratBinom (x + 1) (k + 1) = ratBinom x k + ratBinom x (k + 1) := by
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfk1 : (Nat.factorial (k + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  unfold ratBinom
  have hprod : ∏ j ∈ Finset.range (k + 1), (x + 1 - (j : ℚ)) =
      (x + 1) * ∏ j ∈ Finset.range k, (x - (j : ℚ)) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by push_cast; ring
  rw [hprod, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma ratBinom_natCast (n k : ℕ) : ratBinom (n : ℚ) k = (Nat.choose n k : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp only [Nat.cast_zero, ratBinom_zero, Nat.choose_zero_right, Nat.cast_one]
    | succ k =>
      unfold ratBinom
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, mul_zero, zero_div, Nat.choose_zero_succ]
  | succ n ih =>
    cases k with
    | zero => simp only [ratBinom_zero, Nat.choose_zero_right, Nat.cast_one]
    | succ k =>
      push_cast
      rw [ratBinom_pascal, ih k, ih (k + 1), Nat.choose_succ_succ]
      push_cast
      ring

private lemma ratBinom_neg (x : ℚ) (k : ℕ) :
    ratBinom (-x) k = (-1 : ℚ) ^ k * ratBinom (x + (k : ℚ) - 1) k := by
  unfold ratBinom
  have hprod : ∏ j ∈ Finset.range k, (-x - (j : ℚ)) =
      (-1 : ℚ) ^ k * ∏ j ∈ Finset.range k, (x + (j : ℚ)) := by
    calc
      ∏ j ∈ Finset.range k, (-x - (j : ℚ))
          = ∏ j ∈ Finset.range k, ((-1 : ℚ) * (x + (j : ℚ))) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (-1 : ℚ) ^ k * ∏ j ∈ Finset.range k, (x + (j : ℚ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hrev : ∏ j ∈ Finset.range k, (x + (k : ℚ) - 1 - (j : ℚ)) =
      ∏ j ∈ Finset.range k, (x + (j : ℚ)) := by
    have h := Finset.prod_range_reflect (fun j : ℕ => x + (j : ℚ)) k
    rw [← h]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hlt : j < k := Finset.mem_range.mp hj
    have hsub : ((k - 1 - j : ℕ) : ℚ) = (k : ℚ) - 1 - (j : ℚ) := by
      have hk1 : 1 ≤ k := by omega
      have hjk : j ≤ k - 1 := by omega
      rw [Nat.cast_sub hjk, Nat.cast_sub hk1, Nat.cast_one]
    rw [hsub]
    ring
  rw [hprod, hrev]
  ring

private lemma ratBinom_neg_natCast (n k : ℕ) (hn : 1 ≤ n) :
    ratBinom (-(n : ℚ)) k = (-1 : ℚ) ^ k * (Nat.choose (n - 1 + k) k : ℚ) := by
  rw [ratBinom_neg]
  have heq : (n : ℚ) + (k : ℚ) - 1 = ((n - 1 + k : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [heq, ratBinom_natCast]

/-- Polynomial Chu-Vandermonde identity for `ratBinom` over `ℚ`. -/
private lemma ratBinom_vandermonde (x y : ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ratBinom x k * ratBinom y (n - k)) = ratBinom (x + y) n := by
  -- Fix `y` and compare univariate polynomials of degree `≤ n` at `a = 0, 1, ..., n`,
  -- then fix `a : ℕ` and compare at `b = 0, 1, ..., n` using `Nat.add_choose_eq`.
  let ratBinomPoly (k : ℕ) : Polynomial ℚ :=
    Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
      ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))
  have heval : ∀ (z : ℚ) (k : ℕ), Polynomial.eval z (ratBinomPoly k) = ratBinom z k := by
    intro z k
    rw [ratBinom, div_eq_mul_inv, mul_comm]
    simp only [ratBinomPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have hnat : ∀ a b : ℕ,
      (∑ k ∈ Finset.range (n + 1), ratBinom (a : ℚ) k * ratBinom (b : ℚ) (n - k)) =
        ratBinom ((a : ℚ) + (b : ℚ)) n := by
    intro a b
    have hv := Nat.add_choose_eq a b n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Nat.choose a i * Nat.choose b j) n] at hv
    have hvq : (∑ k ∈ Finset.range (n + 1),
        (Nat.choose a k : ℚ) * (Nat.choose b (n - k) : ℚ)) =
        (Nat.choose (a + b) n : ℚ) := by exact_mod_cast hv.symm
    simp only [ratBinom_natCast]
    rw [hvq, ← Nat.cast_add, ratBinom_natCast]
  have hpoly_eq : ∀ P Q : Polynomial ℚ, (∀ m : ℕ, Polynomial.eval (m : ℚ) P =
      Polynomial.eval (m : ℚ) Q) → P = Q := by
    intro P Q hPQ
    by_contra hne
    have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
    let S : Finset ℚ := (Finset.range ((P - Q).natDegree + 1)).image (fun m : ℕ => (m : ℚ))
    have hcard : S.card = (P - Q).natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub_roots : S.val ⊆ (P - Q).roots := by
      intro z hz
      have hmem : z ∈ S := hz
      rcases Finset.mem_image.mp hmem with ⟨m, _, rfl⟩
      rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, hPQ m, sub_self]
    have hle : S.card ≤ (P - Q).natDegree :=
      (Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub_roots)).trans
        (Polynomial.card_roots' (P - Q))
    omega
  have hnat_left : ∀ a : ℕ,
      (∑ k ∈ Finset.range (n + 1), ratBinom (a : ℚ) k * ratBinom y (n - k)) =
        ratBinom ((a : ℚ) + y) n := by
    intro a
    let P : Polynomial ℚ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (ratBinom (a : ℚ) k) * ratBinomPoly (n - k)
    let Q : Polynomial ℚ := (ratBinomPoly n).comp (Polynomial.C (a : ℚ) + Polynomial.X)
    have hPQ : P = Q := hpoly_eq P Q fun b => by
      simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, heval]
      exact hnat a b
    have := congrArg (Polynomial.eval y) hPQ
    simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, heval] using this
  let P : Polynomial ℚ :=
    ∑ k ∈ Finset.range (n + 1), ratBinomPoly k * Polynomial.C (ratBinom y (n - k))
  let Q : Polynomial ℚ := (ratBinomPoly n).comp (Polynomial.X + Polynomial.C y)
  have hPQ : P = Q := hpoly_eq P Q fun a => by
    simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, heval]
    exact hnat_left a
  have := congrArg (Polynomial.eval x) hPQ
  simpa only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, heval] using this

/-- Integer-valuedness of `ratBinom (m : ℤ) k` for every integer `m : ℤ` and `k : ℕ`. -/
private def intBinom (m : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ m then (Nat.choose m.toNat k : ℤ)
  else (-1 : ℤ) ^ k * (Nat.choose ((-m).toNat - 1 + k) k : ℤ)

private lemma intBinom_cast_rat (m : ℤ) (k : ℕ) :
    (intBinom m k : ℚ) = ratBinom (m : ℚ) k := by
  unfold intBinom
  split_ifs with hm
  · have heq : (m : ℚ) = (m.toNat : ℚ) := by
      have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
      exact_mod_cast this.symm
    rw [heq, ratBinom_natCast, Int.cast_natCast]
  · push Not at hm
    set n : ℕ := (-m).toNat
    have hn1 : 1 ≤ n := by omega
    have heq : (m : ℚ) = -(n : ℚ) := by
      have : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hm' : m = -(n : ℤ) := by omega
      exact_mod_cast hm'
    rw [heq, ratBinom_neg_natCast n k hn1]
    push_cast
    rfl

private lemma intBinom_natCast (n k : ℕ) : intBinom (n : ℤ) k = (Nat.choose n k : ℤ) := by
  exact_mod_cast (intBinom_cast_rat (n : ℤ) k).trans (ratBinom_natCast n k)

private lemma intBinom_neg_natCast (n k : ℕ) (hn : 1 ≤ n) :
    intBinom (-(n : ℤ)) k = (-1 : ℤ) ^ k * (Nat.choose (n - 1 + k) k : ℤ) := by
  have h : ((intBinom (-(n : ℤ)) k : ℤ) : ℚ) =
      ((-1 : ℤ) ^ k * (Nat.choose (n - 1 + k) k : ℤ) : ℚ) := by
    rw [intBinom_cast_rat]
    push_cast
    exact ratBinom_neg_natCast n k hn
  exact_mod_cast h

private lemma intBinom_vandermonde (a b : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), intBinom a k * intBinom b (n - k)) = intBinom (a + b) n := by
  have h : ((∑ k ∈ Finset.range (n + 1), intBinom a k * intBinom b (n - k) : ℤ) : ℚ) =
      (intBinom (a + b) n : ℚ) := by
    push_cast
    simp only [intBinom_cast_rat, Int.cast_add]
    exact ratBinom_vandermonde (a : ℚ) (b : ℚ) n
  exact_mod_cast h

private lemma choose_split_identity_le (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (k + 1),
      (Nat.choose (N + j) j : ℤ) * (Nat.choose (N - j) (k - j) : ℤ)) =
      (Nat.choose (2 * N + 1) k : ℤ) := by
  have hv := intBinom_vandermonde (-(N : ℤ) - 1) ((k : ℤ) - (N : ℤ) - 1) k
  have hrhs : intBinom (-(N : ℤ) - 1 + ((k : ℤ) - (N : ℤ) - 1)) k =
      (-1 : ℤ) ^ k * (Nat.choose (2 * N + 1) k : ℤ) := by
    have ha : -(N : ℤ) - 1 + ((k : ℤ) - (N : ℤ) - 1) = -((2 * N + 2 - k : ℕ) : ℤ) := by omega
    rw [ha, intBinom_neg_natCast (2 * N + 2 - k) k (by omega)]
    have hb : 2 * N + 2 - k - 1 + k = 2 * N + 1 := by omega
    rw [hb]
  have hlhs : ∀ j ∈ Finset.range (k + 1),
      intBinom (-(N : ℤ) - 1) j * intBinom ((k : ℤ) - (N : ℤ) - 1) (k - j) =
        (-1 : ℤ) ^ k * ((Nat.choose (N + j) j : ℤ) * (Nat.choose (N - j) (k - j) : ℤ)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) := by omega
    have h2 : (k : ℤ) - (N : ℤ) - 1 = -((N + 1 - k : ℕ) : ℤ) := by omega
    rw [h1, h2, intBinom_neg_natCast (N + 1) j (by omega),
      intBinom_neg_natCast (N + 1 - k) (k - j) (by omega)]
    have hb1 : N + 1 - 1 + j = N + j := by omega
    have hb2 : N + 1 - k - 1 + (k - j) = N - j := by omega
    rw [hb1, hb2]
    have hpow : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (k - j) = (-1 : ℤ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    calc
      ((-1 : ℤ) ^ j * (Nat.choose (N + j) j : ℤ)) *
          ((-1 : ℤ) ^ (k - j) * (Nat.choose (N - j) (k - j) : ℤ))
          = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (k - j)) *
              ((Nat.choose (N + j) j : ℤ) * (Nat.choose (N - j) (k - j) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ k * ((Nat.choose (N + j) j : ℤ) * (Nat.choose (N - j) (k - j) : ℤ)) := by
          rw [hpow]
  rw [Finset.sum_congr rfl hlhs, ← Finset.mul_sum, hrhs] at hv
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0)) hv

private lemma alternating_finite_diff_choose (m a d : ℕ) (hm : m ≤ d) :
    (∑ r ∈ Finset.range (m + 1), (-1 : ℤ) ^ r * (Nat.choose m r : ℤ) *
      (Nat.choose (a + r) d : ℤ)) = (-1 : ℤ) ^ m * (Nat.choose a (d - m) : ℤ) := by
  induction m generalizing a d with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, add_zero, Nat.sub_zero, one_mul]
  | succ m ih =>
    have hd1 : 1 ≤ d := by omega
    have hsplit : ∑ r ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ r * (Nat.choose (m + 1) r : ℤ) * (Nat.choose (a + r) d : ℤ) =
        (∑ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ r * (Nat.choose m r : ℤ) * (Nat.choose (a + r) d : ℤ)) -
        (∑ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ r * (Nat.choose m r : ℤ) * (Nat.choose (a + 1 + r) d : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (r + 1) * (Nat.choose (m + 1) (r + 1) : ℤ) *
            (Nat.choose (a + (r + 1)) d : ℤ) =
          (-1 : ℤ) ^ (r + 1) * (Nat.choose m (r + 1) : ℤ) * (Nat.choose (a + (r + 1)) d : ℤ) -
            (-1 : ℤ) ^ r * (Nat.choose m r : ℤ) * (Nat.choose (a + 1 + r) d : ℤ) := by
        intro r _
        rw [Nat.choose_succ_succ, pow_succ]
        have ha : a + (r + 1) = a + 1 + r := by omega
        rw [ha]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hfirst : (∑ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (r + 1) * (Nat.choose m (r + 1) : ℤ) *
            (Nat.choose (a + (r + 1)) d : ℤ)) + (Nat.choose a d : ℤ) =
          ∑ r ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ r * (Nat.choose m r : ℤ) * (Nat.choose (a + r) d : ℤ) := by
        have h := Finset.sum_range_succ' (fun r =>
          (-1 : ℤ) ^ r * (Nat.choose m r : ℤ) * (Nat.choose (a + r) d : ℤ)) (m + 1)
        rw [Finset.sum_range_succ] at h
        have htop : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
        simp only [htop, Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero,
          Nat.choose_zero_right, Nat.cast_one, one_mul] at h
        linarith
      linarith
    rw [hsplit, ih a d (by omega), ih (a + 1) d (by omega)]
    have hdm : d - m = d - (m + 1) + 1 := by omega
    rw [hdm, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

/-- Exact alternating binomial identity (`N : ℕ`):
`∑_{k = 0}^N (-1)^k * binom(2*N + 1, k) * binom(N + k, k) = (-1)^N * b(N + 1)`. -/
theorem alternating_binomial_sum_eq_quotient (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N,
      (-1 : ℤ) ^ k * (Nat.choose (2 * N + 1) k : ℤ) * (Nat.choose (N + k) k : ℤ)) =
      (-1 : ℤ) ^ N * (sunQuotient (N + 1) : ℤ) := by
  rw [← Nat.range_succ_eq_Icc_zero]
  have hstep : ∀ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Nat.choose (2 * N + 1) k : ℤ) * (Nat.choose (N + k) k : ℤ) =
      ∑ j ∈ Finset.range (N + 1),
        (if j ≤ k then (-1 : ℤ) ^ k * (Nat.choose (N + j) j : ℤ) *
          (Nat.choose (N - j) (k - j) : ℤ) * (Nat.choose (N + k) N : ℤ) else 0) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsym : Nat.choose (N + k) k = Nat.choose (N + k) N := by
      rw [← Nat.choose_symm_add, add_comm]
    rw [hsym, ← choose_split_identity_le N k hkN, Finset.mul_sum, Finset.sum_mul]
    have hfilt : (Finset.range (N + 1)).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hfilt]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  unfold sunQuotient
  rw [Nat.add_sub_cancel]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : (Finset.range (N + 1)).filter (fun k => j ≤ k) = Finset.Icc j N := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilt]
  have hshift : ∑ k ∈ Finset.Icc j N,
      (-1 : ℤ) ^ k * (Nat.choose (N + j) j : ℤ) * (Nat.choose (N - j) (k - j) : ℤ) *
        (Nat.choose (N + k) N : ℤ) =
      (-1 : ℤ) ^ j * (Nat.choose (N + j) j : ℤ) *
        ∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℤ) ^ r * (Nat.choose (N - j) r : ℤ) * (Nat.choose (N + j + r) N : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨j + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hkj : j + (k - j) = k := by omega
      have hnk : N + j + (k - j) = N + k := by omega
      rw [hnk, ← hkj, pow_add, hkj]
      ring
  rw [hshift, alternating_finite_diff_choose (N - j) (N + j) N (by omega)]
  have hsub : N - (N - j) = j := by omega
  have hpow : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (N - j) = (-1 : ℤ) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hjN]
  rw [hsub]
  calc
    (-1 : ℤ) ^ j * (Nat.choose (N + j) j : ℤ) *
        ((-1 : ℤ) ^ (N - j) * (Nat.choose (N + j) j : ℤ))
        = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (N - j)) * (Nat.choose (N + j) j : ℤ) ^ 2 := by ring
    _ = (-1 : ℤ) ^ N * (Nat.choose (N + j) j : ℤ) ^ 2 := by rw [hpow]

private lemma half_sum_choose_sq_odd (N : ℕ) :
    2 * (∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N + 1) k : ℤ) ^ 2) =
      (Nat.choose (4 * N + 2) (2 * N + 1) : ℤ) := by
  have hfull : (∑ k ∈ Finset.range (2 * N + 2), (Nat.choose (2 * N + 1) k : ℤ) ^ 2) =
      (Nat.choose (4 * N + 2) (2 * N + 1) : ℤ) := by
    have h2 : 2 * (2 * N + 1) = 4 * N + 2 := by omega
    rw [← h2]
    have hsum : ∑ k ∈ Finset.range (2 * N + 2), Nat.choose (2 * N + 1) k ^ 2 =
        Nat.choose (2 * (2 * N + 1)) (2 * N + 1) := by
      have hv := Nat.add_choose_eq (2 * N + 1) (2 * N + 1) (2 * N + 1)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => Nat.choose (2 * N + 1) i * Nat.choose (2 * N + 1) j) (2 * N + 1),
        ← two_mul] at hv
      rw [hv]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ 2 * N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.choose_symm hle, sq]
    exact_mod_cast hsum
  rw [← hfull]
  have hsplit : 2 * N + 2 = (N + 1) + (N + 1) := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  have hrefl : ∑ x ∈ Finset.range (N + 1), (Nat.choose (2 * N + 1) (N + 1 + x) : ℤ) ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (Nat.choose (2 * N + 1) k : ℤ) ^ 2 := by
    rw [← Finset.sum_range_reflect
      (fun k => (Nat.choose (2 * N + 1) k : ℤ) ^ 2) (N + 1)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt : x < N + 1 := Finset.mem_range.mp hx
    have hle : N + 1 + x ≤ 2 * N + 1 := by omega
    have hsub : 2 * N + 1 - (N + 1 + x) = N + 1 - 1 - x := by omega
    rw [← Nat.choose_symm hle, hsub]
  rw [hrefl, two_mul]

/-- Universal second-difference Chu-Vandermonde identity (`M : ℕ`):
with `q = 3 * M + 1` and `f_k(r) = binom(M + r * q, k)`, summing `(f_k(-1) - 2*f_k(0) + f_k(1))^2`
over `0 ≤ k ≤ 2 * M` yields
`3 * b(2*M + 1) = 4*C(5*M+1, M) - C(8*M+1, 4*M) + 4*((-1)^M - 1)*C(2*M, M) + ∑ (Δ² f_k)^2`. -/
theorem second_difference_identity (M : ℕ) :
    3 * (sunQuotient (2 * M + 1) : ℤ) =
      4 * (Nat.choose (5 * M + 1) M : ℤ) - (Nat.choose (8 * M + 1) (4 * M) : ℤ) +
        4 * ((-1 : ℤ) ^ M - 1) * (Nat.choose (2 * M) M : ℤ) +
        ∑ k ∈ Finset.Icc 0 (2 * M),
          ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
            2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2 := by
  set S : Finset ℕ := Finset.range (2 * M + 1)
  have hIcc : Finset.Icc 0 (2 * M) = S := (Nat.range_succ_eq_Icc_zero (2 * M)).symm
  rw [hIcc]
  set f1 : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ)
  set f0 : ℕ → ℤ := fun k => (Nat.choose M k : ℤ)
  set fp : ℕ → ℤ := fun k => (Nat.choose (4 * M + 1) k : ℤ)
  have hexp : ∑ k ∈ S, (f1 k - 2 * f0 k + fp k) ^ 2 =
      (∑ k ∈ S, f1 k ^ 2) + 2 * (∑ k ∈ S, f1 k * fp k) + (∑ k ∈ S, fp k ^ 2) +
        4 * (∑ k ∈ S, f0 k ^ 2) - 4 * (∑ k ∈ S, f0 k * f1 k) -
        4 * (∑ k ∈ S, f0 k * fp k) := by
    have hpt : ∀ k ∈ S, (f1 k - 2 * f0 k + fp k) ^ 2 =
        f1 k ^ 2 + 2 * (f1 k * fp k) + fp k ^ 2 + 4 * f0 k ^ 2 -
          4 * (f0 k * f1 k) - 4 * (f0 k * fp k) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Sum 1: `∑ f1^2 = sunQuotient (2*M + 1)`
  have hs1 : ∑ k ∈ S, f1 k ^ 2 = (sunQuotient (2 * M + 1) : ℤ) := by
    unfold sunQuotient
    rw [Nat.add_sub_cancel]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    simp only [f1, mul_pow, h1, one_mul]
  -- Sum 2: `∑ f1 * fp = sunQuotient (2*M + 1)` by `alternating_binomial_sum_eq_quotient (2*M)`
  have hs2 : ∑ k ∈ S, f1 k * fp k = (sunQuotient (2 * M + 1) : ℤ) := by
    have halt := alternating_binomial_sum_eq_quotient (2 * M)
    have h2 : 2 * (2 * M) + 1 = 4 * M + 1 := by omega
    have hpow : (-1 : ℤ) ^ (2 * M) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hIcc, h2, hpow, one_mul] at halt
    rw [← halt]
    exact Finset.sum_congr rfl fun k _ => by simp only [f1, fp]; ring
  -- Sum 3: `∑ fp^2 = C(8*M + 1, 4*M)`
  have hs3 : ∑ k ∈ S, fp k ^ 2 = (Nat.choose (8 * M + 1) (4 * M) : ℤ) := by
    have hh := half_sum_choose_sq_odd (2 * M)
    have h1 : 2 * (2 * M) + 1 = 4 * M + 1 := by omega
    have h2 : 4 * (2 * M) + 2 = 2 * (4 * M + 1) := by omega
    rw [h1, h2] at hh
    have hc : Nat.choose (2 * (4 * M + 1)) (4 * M + 1) = 2 * Nat.choose (8 * M + 1) (4 * M) := by
      have := choose_two_mul_eq_two_mul (4 * M + 1) (by omega)
      have ha : 2 * (4 * M + 1) - 1 = 8 * M + 1 := by omega
      rw [ha, Nat.add_sub_cancel] at this
      exact this
    have hcz : (Nat.choose (2 * (4 * M + 1)) (4 * M + 1) : ℤ) =
        2 * (Nat.choose (8 * M + 1) (4 * M) : ℤ) := by exact_mod_cast hc
    rw [hcz] at hh
    linarith
  -- Helper: truncate `S` to `range (M + 1)` when `f0 k` is a factor
  have htrunc : ∀ g : ℕ → ℤ,
      ∑ k ∈ S, f0 k * g k = ∑ k ∈ Finset.range (M + 1), (Nat.choose M (M - k) : ℤ) * g k := by
    intro g
    have hsub : Finset.range (M + 1) ⊆ S := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [f0, Nat.choose_symm hle]
    · intro k _ hnk
      have hgt : M < k := by rw [Finset.mem_range] at hnk; omega
      simp only [f0, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
  -- Sum 4: `∑ f0^2 = C(2*M, M)`
  have hs4 : ∑ k ∈ S, f0 k ^ 2 = (Nat.choose (2 * M) M : ℤ) := by
    have hsq : ∑ k ∈ S, f0 k ^ 2 = ∑ k ∈ S, f0 k * f0 k :=
      Finset.sum_congr rfl fun _ _ => sq _
    rw [hsq, htrunc f0]
    have hv := intBinom_vandermonde (M : ℤ) (M : ℤ) M
    simp only [intBinom_natCast] at hv
    have h2 : (M : ℤ) + (M : ℤ) = ((2 * M : ℕ) : ℤ) := by omega
    rw [h2, intBinom_natCast] at hv
    rw [← hv]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- Sum 5: `∑ f0 * f1 = (-1)^M * C(2*M, M)`
  have hs5 : ∑ k ∈ S, f0 k * f1 k = (-1 : ℤ) ^ M * (Nat.choose (2 * M) M : ℤ) := by
    rw [htrunc f1]
    have hv := intBinom_vandermonde (-((2 * M + 1 : ℕ) : ℤ)) (M : ℤ) M
    have hrhs : intBinom (-((2 * M + 1 : ℕ) : ℤ) + (M : ℤ)) M =
        (-1 : ℤ) ^ M * (Nat.choose (2 * M) M : ℤ) := by
      have ha : -((2 * M + 1 : ℕ) : ℤ) + (M : ℤ) = -((M + 1 : ℕ) : ℤ) := by omega
      rw [ha, intBinom_neg_natCast (M + 1) M (by omega), Nat.add_sub_cancel, two_mul]
    rw [hrhs] at hv
    rw [← hv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intBinom_neg_natCast (2 * M + 1) k (by omega), intBinom_natCast, Nat.add_sub_cancel]
    simp only [f1, mul_comm]
  -- Sum 6: `∑ f0 * fp = C(5*M + 1, M)`
  have hs6 : ∑ k ∈ S, f0 k * fp k = (Nat.choose (5 * M + 1) M : ℤ) := by
    rw [htrunc fp]
    have hv := intBinom_vandermonde ((4 * M + 1 : ℕ) : ℤ) (M : ℤ) M
    have ha : ((4 * M + 1 : ℕ) : ℤ) + (M : ℤ) = ((5 * M + 1 : ℕ) : ℤ) := by omega
    rw [ha] at hv
    simp only [intBinom_natCast] at hv
    rw [← hv]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hexp, hs1, hs2, hs3, hs4, hs5, hs6]
  ring

/-! ### Section 2: Elementary `p`-adic localization arithmetic on `ℚ` -/

private lemma isPadicZeroMod_iff (p e : ℕ) (x : ℚ) :
    IsPadicZeroMod p e x ↔ ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime (p : ℤ) b ∧
      x = ((p : ℤ) ^ e * a : ℚ) / (b : ℚ) := by
  constructor
  · rintro ⟨hcop, k, hk⟩
    refine ⟨k, (x.den : ℤ), Nat.cast_ne_zero.mpr x.den_nz, Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
    conv_lhs => rw [← x.num_div_den, hk]
    push_cast; rfl
  · rintro ⟨a, b, hb, hcop, rfl⟩
    by_cases hp0 : p = 0
    · subst hp0
      have hb1 : IsUnit b := isCoprime_zero_left.mp (by simpa only [Nat.cast_zero] using hcop)
      rcases e with _ | e
      · rcases Int.isUnit_iff.mp hb1 with rfl | rfl
        · refine ⟨?_, ?_⟩
          · simp only [pow_zero, one_mul, Int.cast_one, div_one, Rat.den_intCast,
              Nat.coprime_zero_left]
          · simp only [pow_zero, one_dvd]
        · have hneg : (((0 : ℕ) : ℤ) ^ 0 * a : ℚ) / ((-1 : ℤ) : ℚ) = ((-a : ℤ) : ℚ) := by
            push_cast; ring
          rw [hneg]
          exact ⟨by simp only [Rat.den_intCast, Nat.coprime_zero_left],
            by simp only [pow_zero, one_dvd]⟩
      · have hz0 : (((0 : ℕ) : ℤ) ^ (e + 1) * a : ℚ) / (b : ℚ) = 0 := by
          simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero e), zero_mul, Int.cast_zero,
            zero_div]
        rw [hz0]
        exact ⟨by simp only [Rat.den_zero, Nat.coprime_zero_left],
          by simp only [Rat.num_zero, dvd_zero]⟩
    · set q : ℚ := ((p : ℤ) ^ e * a : ℚ) / (b : ℚ)
      have hqb : (q.num : ℚ) * (b : ℚ) = ((p : ℤ) ^ e * a : ℚ) * (q.den : ℚ) := by
        have h1 : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
        have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
        exact (div_eq_div_iff hd hbq).mp h1.symm
      have hqbz : q.num * b = (p : ℤ) ^ e * a * (q.den : ℤ) := by exact_mod_cast hqb
      have hcop_qd : IsCoprime q.num (q.den : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
      have hdvd_den : (q.den : ℤ) ∣ b :=
        hcop_qd.symm.dvd_of_dvd_mul_left ⟨(p : ℤ) ^ e * a, by linarith⟩
      have hcop_pd : Nat.Coprime p q.den := by
        rw [← Nat.isCoprime_iff_coprime]
        rcases hdvd_den with ⟨c, hbc⟩
        rw [hbc] at hcop
        exact hcop.of_mul_right_left
      have hcop_pe_b : IsCoprime ((p : ℤ) ^ e) b := hcop.pow_left
      have hdvd_num : (p : ℤ) ^ e ∣ q.num :=
        hcop_pe_b.dvd_of_dvd_mul_right ⟨a * (q.den : ℤ), by linarith⟩
      exact ⟨hcop_pd, hdvd_num⟩

private lemma isPadicZeroMod_zero (p e : ℕ) : IsPadicZeroMod p e 0 := by
  refine ⟨?_, dvd_zero _⟩
  simp only [Rat.den_zero, Nat.coprime_one_right_eq_true]

private lemma isPadicZeroMod_intCast (p e : ℕ) (z : ℤ) (hz : (p : ℤ) ^ e ∣ z) :
    IsPadicZeroMod p e (z : ℚ) := by
  refine ⟨?_, ?_⟩
  · simp only [Rat.den_intCast, Nat.coprime_one_right_eq_true]
  · simpa only [Rat.num_intCast] using hz

private lemma isPadicZeroMod_of_int (p : ℕ) (z : ℤ) : IsPadicZeroMod p 0 (z : ℚ) :=
  isPadicZeroMod_intCast p 0 z (by simp only [pow_zero, one_dvd])

private lemma isPadicZeroMod_nat (p n : ℕ) : IsPadicZeroMod p 0 (n : ℚ) := by
  simpa only [Int.cast_natCast] using isPadicZeroMod_of_int p (n : ℤ)

private lemma not_prime_four : ¬ Nat.Prime 4 :=
  fun h => by have := h.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩; omega

private lemma not_prime_six : ¬ Nat.Prime 6 :=
  fun h => by have := h.eq_one_or_self_of_dvd 2 ⟨3, rfl⟩; omega

private lemma prime_seven : Nat.Prime 7 := by
  rw [Nat.prime_def_lt]
  refine ⟨by omega, fun m hm hd => ?_⟩
  interval_cases m <;> omega

private lemma prime_ge_seven_of_mod3_eq1 {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    7 ≤ p := by
  by_contra hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hp6 : p ≤ 6 := by omega
  interval_cases p
  · omega
  · omega
  · exact not_prime_four hp
  · omega
  · exact not_prime_six hp

private lemma isPadicZeroMod_one (p : ℕ) : IsPadicZeroMod p 0 1 := by
  simpa only [Int.cast_one] using isPadicZeroMod_of_int p 1

private lemma isPadicZeroMod_ofNat (p n : ℕ) [n.AtLeastTwo] :
    IsPadicZeroMod p 0 (OfNat.ofNat n : ℚ) := by
  simpa only [Int.cast_ofNat] using isPadicZeroMod_of_int p (OfNat.ofNat n)

private lemma isPadicZeroMod_neg_ofNat (p n : ℕ) [n.AtLeastTwo] :
    IsPadicZeroMod p 0 (-(OfNat.ofNat n : ℚ)) := by
  simpa only [Int.cast_neg, Int.cast_ofNat] using isPadicZeroMod_of_int p (-(OfNat.ofNat n))

private lemma coprime_prime_of_ge5 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsCoprime (p : ℤ) 2 ∧ IsCoprime (p : ℤ) 3 ∧ IsCoprime (p : ℤ) 6 := by
  have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) (by omega : 2 < p))
  have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 3) (by omega : 3 < p))
  have h6 : Nat.Coprime p 6 := by simpa only [show 2 * 3 = 6 from rfl] using h2.mul_right h3
  exact ⟨Nat.isCoprime_iff_coprime.mpr h2, Nat.isCoprime_iff_coprime.mpr h3,
    Nat.isCoprime_iff_coprime.mpr h6⟩

private lemma isPadicZeroMod_mono {p e1 e2 : ℕ} {x : ℚ} (hle : e1 ≤ e2)
    (hx : IsPadicZeroMod p e2 x) : IsPadicZeroMod p e1 x :=
  ⟨hx.1, (pow_dvd_pow (p : ℤ) hle).trans hx.2⟩

private lemma isPadicZeroMod_neg {p e : ℕ} {x : ℚ} (hx : IsPadicZeroMod p e x) :
    IsPadicZeroMod p e (-x) := by
  rw [isPadicZeroMod_iff] at hx ⊢
  rcases hx with ⟨a, b, hb, hcop, rfl⟩
  exact ⟨-a, b, hb, hcop, by push_cast; ring⟩

private lemma isPadicZeroMod_add {p e : ℕ} {x y : ℚ}
    (hx : IsPadicZeroMod p e x) (hy : IsPadicZeroMod p e y) :
    IsPadicZeroMod p e (x + y) := by
  rw [isPadicZeroMod_iff] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, hc1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, hc2, rfl⟩
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, hc1.mul_right hc2, ?_⟩
  have h1 : (b1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb1
  have h2 : (b2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb2
  push_cast
  field_simp

private lemma isPadicZeroMod_sub {p e : ℕ} {x y : ℚ}
    (hx : IsPadicZeroMod p e x) (hy : IsPadicZeroMod p e y) :
    IsPadicZeroMod p e (x - y) := by
  rw [sub_eq_add_neg]
  exact isPadicZeroMod_add hx (isPadicZeroMod_neg hy)

private lemma isPadicZeroMod_mul {p e1 e2 : ℕ} {x y : ℚ}
    (hx : IsPadicZeroMod p e1 x) (hy : IsPadicZeroMod p e2 y) :
    IsPadicZeroMod p (e1 + e2) (x * y) := by
  rw [isPadicZeroMod_iff] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, hc1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, hc2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, mul_ne_zero hb1 hb2, hc1.mul_right hc2, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma isPadicZeroMod_pow {p e : ℕ} {x : ℚ} (k : ℕ) (hx : IsPadicZeroMod p e x) :
    IsPadicZeroMod p (k * e) (x ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    exact isPadicZeroMod_one p
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isPadicZeroMod_mul ih hx

private lemma isPadicZeroMod_sum {ι : Type*} (p e : ℕ) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, IsPadicZeroMod p e (f i)) :
    IsPadicZeroMod p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsPadicZeroMod p e) (fun _ _ => isPadicZeroMod_add)
    (isPadicZeroMod_zero p e) hf

private lemma isPadicZeroMod_prod_zero {ι : Type*} (p : ℕ) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, IsPadicZeroMod p 0 (f i)) :
    IsPadicZeroMod p 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsPadicZeroMod p 0)
    (fun _ _ hx hy => by simpa only [zero_add] using isPadicZeroMod_mul hx hy)
    (isPadicZeroMod_one p) hf

private lemma isPadicZeroMod_inv_of_coprime (p : ℕ) (b : ℤ) (hb : b ≠ 0)
    (hcop : IsCoprime (p : ℤ) b) : IsPadicZeroMod p 0 ((b : ℚ)⁻¹) := by
  rw [isPadicZeroMod_iff]
  exact ⟨1, b, hb, hcop, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩

private lemma isPadicZeroMod_inv_one_add (p : ℕ) (hp : p.Prime) {x : ℚ}
    (hx : IsPadicZeroMod p 1 x) : IsPadicZeroMod p 0 ((1 + x)⁻¹) := by
  rw [isPadicZeroMod_iff] at hx ⊢
  rcases hx with ⟨a, b, hb, hcop, rfl⟩
  have hnum_cop : IsCoprime (p : ℤ) (b + (p : ℤ) * a) := by
    rcases hcop with ⟨u, v, huv⟩
    exact ⟨u - v * a, v, by linear_combination huv⟩
  have hnum_ne : b + (p : ℤ) * a ≠ 0 := by
    intro h0
    rw [h0] at hnum_cop
    have hu : IsUnit (p : ℤ) := isCoprime_zero_right.mp hnum_cop
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> have := hp.two_le <;> omega
  refine ⟨b, b + (p : ℤ) * a, hnum_ne, hnum_cop, ?_⟩
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hnq : ((b + (p : ℤ) * a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne
  simp only [pow_one, pow_zero, one_mul]
  push_cast at hnq ⊢
  field_simp

private lemma isPadicZeroMod_intCast_dvd {p e : ℕ} {z : ℤ}
    (hz : IsPadicZeroMod p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  simpa only [Rat.num_intCast] using hz.2

private lemma isPadicZeroMod_div_p {p e : ℕ} (hp : p ≠ 0) {x : ℚ}
    (hx : IsPadicZeroMod p (e + 1) ((p : ℚ) * x)) : IsPadicZeroMod p e x := by
  rw [isPadicZeroMod_iff] at hx ⊢
  rcases hx with ⟨a, b, hb, hcop, heq⟩
  refine ⟨a, b, hb, hcop, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  apply mul_left_cancel₀ hpq
  rw [heq, pow_succ']
  push_cast
  ring

private lemma isPadicZeroMod_q_div_nat {p a : ℕ} (hp : p.Prime) (j : ℕ)
    (hj1 : 1 ≤ j) (hjq : j < p ^ a) :
    IsPadicZeroMod p 1 (((p ^ a : ℕ) : ℚ) / (j : ℚ)) := by
  have hj0 : j ≠ 0 := by omega
  set v : ℕ := j.factorization p
  have hdvd : p ^ v ∣ j := Nat.ordProj_dvd j p
  rcases hdvd with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; omega
  have hndvd : ¬ p ∣ u := by
    intro hpu
    have h1 : p ^ (v + 1) ∣ j := by
      rcases hpu with ⟨w, rfl⟩
      exact ⟨w, by rw [hu, pow_succ, mul_assoc]⟩
    have hle : v + 1 ≤ j.factorization p :=
      (hp.pow_dvd_iff_le_factorization hj0).mp h1
    omega
  have hcop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hndvd
  have hva : v < a := by
    by_contra hge
    push Not at hge
    have hle : p ^ a ≤ p ^ v := Nat.pow_le_pow_right hp.pos hge
    have hle2 : p ^ v ≤ j := Nat.le_of_dvd (by omega) ⟨u, hu⟩
    omega
  rw [isPadicZeroMod_iff]
  refine ⟨((p ^ (a - v - 1) : ℕ) : ℤ), (u : ℤ), by omega,
    Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
  have hpv : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  have hexp : 1 + (a - v - 1) + v = a := by omega
  have hexp : a = 1 + (a - v - 1) + v := by omega
  rw [hu]
  conv_lhs => rw [hexp, pow_add, pow_add]
  simp only [v]; push_cast; field_simp

/-- Elementary product expansion modulo `p ^ 4`: if `x_i ≡ 0 (mod p)` for all `i ∈ s` and `p ≥ 5`
is prime, then `∏_{i ∈ s} (1 + x_i)` agrees modulo `p ^ 4` with the degree-`3` Newton-polynomial
truncation in the power sums `σ_d = ∑_{i ∈ s} x_i ^ d` (`d = 1, 2, 3`). -/
private lemma prod_one_add_mod_p4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ Finset.Icc 1 n, IsPadicZeroMod p 1 (x i)) :
    let s1 : ℚ := ∑ i ∈ Finset.Icc 1 n, x i
    let s2 : ℚ := ∑ i ∈ Finset.Icc 1 n, x i ^ 2
    let s3 : ℚ := ∑ i ∈ Finset.Icc 1 n, x i ^ 3
    IsPadicZeroMod p 4
      ((∏ i ∈ Finset.Icc 1 n, (1 + x i)) -
        (1 + s1 + (s1 ^ 2 - s2) / 2 + (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6)) := by
  have hinv6 : IsPadicZeroMod p 0 ((6 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 6 (by norm_num) (coprime_prime_of_ge5 hp hp5).2.2
  induction n with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hemp, Finset.prod_empty, Finset.sum_empty]
    norm_num
    exact isPadicZeroMod_zero p 4
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have hxm : IsPadicZeroMod p 1 (x (m + 1)) :=
      hx (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hih := ih fun i hi => hx i (by rw [hIcc]; exact Finset.mem_insert_of_mem hi)
    set t1 : ℚ := ∑ i ∈ Finset.Icc 1 m, x i
    set t2 : ℚ := ∑ i ∈ Finset.Icc 1 m, x i ^ 2
    set t3 : ℚ := ∑ i ∈ Finset.Icc 1 m, x i ^ 3
    set P : ℚ := ∏ i ∈ Finset.Icc 1 m, (1 + x i)
    set E : ℚ := 1 + t1 + (t1 ^ 2 - t2) / 2 + (t1 ^ 3 - 3 * t1 * t2 + 2 * t3) / 6
    set y : ℚ := x (m + 1)
    set E' : ℚ := 1 + (t1 + y) + ((t1 + y) ^ 2 - (t2 + y ^ 2)) / 2 +
      ((t1 + y) ^ 3 - 3 * (t1 + y) * (t2 + y ^ 2) + 2 * (t3 + y ^ 3)) / 6
    change IsPadicZeroMod p 4
      ((∏ i ∈ Finset.Icc 1 (m + 1), (1 + x i)) - _)
    simp only [hIcc, Finset.prod_insert hnotmem, Finset.sum_insert hnotmem]
    change IsPadicZeroMod p 4
      ((1 + y) * P -
        (1 + (y + t1) + ((y + t1) ^ 2 - (y ^ 2 + t2)) / 2 +
          ((y + t1) ^ 3 - 3 * (y + t1) * (y ^ 2 + t2) + 2 * (y ^ 3 + t3)) / 6))
    simp only [add_comm y t1, add_comm (y ^ 2) t2, add_comm (y ^ 3) t3]
    change IsPadicZeroMod p 4 ((1 + y) * P - E')
    rw [show (1 + y) * P - E' = (1 + y) * (P - E) + ((1 + y) * E - E') by ring]
    refine isPadicZeroMod_add ?_ ?_
    · have h1y : IsPadicZeroMod p 0 (1 + y) :=
        isPadicZeroMod_add (isPadicZeroMod_one p) (isPadicZeroMod_mono (by omega) hxm)
      simpa only [zero_add] using isPadicZeroMod_mul h1y hih
    · have hrem : (1 + y) * E - E' =
          (6 : ℚ)⁻¹ * (y * (t1 ^ 3 - 3 * t1 * t2 + 2 * t3)) := by
        simp only [E, E']
        ring
      rw [hrem]
      have ht1 : IsPadicZeroMod p 1 t1 :=
        isPadicZeroMod_sum p 1 _ _ fun i hi =>
          hx i (by rw [hIcc]; exact Finset.mem_insert_of_mem hi)
      have ht2 : IsPadicZeroMod p 2 t2 :=
        isPadicZeroMod_sum p 2 _ _ fun i hi => by
          simpa only [show 2 * 1 = 2 from rfl] using
            isPadicZeroMod_pow 2 (hx i (by rw [hIcc]; exact Finset.mem_insert_of_mem hi))
      have ht3 : IsPadicZeroMod p 3 t3 :=
        isPadicZeroMod_sum p 3 _ _ fun i hi => by
          simpa only [show 3 * 1 = 3 from rfl] using
            isPadicZeroMod_pow 3 (hx i (by rw [hIcc]; exact Finset.mem_insert_of_mem hi))
      have hcub : IsPadicZeroMod p 3 (t1 ^ 3 - 3 * t1 * t2 + 2 * t3) := by
        have ha : IsPadicZeroMod p 3 (t1 ^ 3) := by
          simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 ht1
        have hb : IsPadicZeroMod p 3 (3 * t1 * t2) := by
          rw [mul_assoc]
          simpa only [zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) (isPadicZeroMod_mul ht1 ht2)
        have hc : IsPadicZeroMod p 3 (2 * t3) := by
          simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 2) ht3
        exact isPadicZeroMod_add (isPadicZeroMod_sub ha hb) hc
      have hyc : IsPadicZeroMod p 4 (y * (t1 ^ 3 - 3 * t1 * t2 + 2 * t3)) :=
        isPadicZeroMod_mul hxm hcub
      simpa only [zero_add] using isPadicZeroMod_mul hinv6 hyc

private lemma choose_add_eq_prod (A L : ℕ) :
    (Nat.choose (A + L) L : ℚ) = ∏ j ∈ Finset.Icc 1 L, (1 + (A : ℚ) / (j : ℚ)) := by
  induction L with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, hemp, Finset.prod_empty]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnm, ← ih]
    have hstep : (m + 1) * Nat.choose (A + m + 1) (m + 1) =
        (A + m + 1) * Nat.choose (A + m) m := by
      have h := Nat.add_one_mul_choose_eq (A + m) m; linarith
    have hq : ((m : ℚ) + 1) * (Nat.choose (A + (m + 1)) (m + 1) : ℚ) =
        ((A : ℚ) + (m : ℚ) + 1) * (Nat.choose (A + m) m : ℚ) := by
      have ha : A + (m + 1) = A + m + 1 := by omega
      rw [ha]
      exact_mod_cast hstep
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm1
    rw [hq]
    push_cast
    field_simp
    ring

private lemma choose_sub_one_eq_prod (q L : ℕ) (hL : L < q) :
    (Nat.choose (q - 1) L : ℚ) =
      (-1 : ℚ) ^ L * ∏ j ∈ Finset.Icc 1 L, (1 - (q : ℚ) / (j : ℚ)) := by
  induction L with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, hemp, Finset.prod_empty, mul_one]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnm, pow_succ, show (-1 : ℚ) ^ m * -1 *
      ((1 - (q : ℚ) / ((m + 1 : ℕ) : ℚ)) * ∏ j ∈ Finset.Icc 1 m, (1 - (q : ℚ) / (j : ℚ))) =
      -((1 - (q : ℚ) / ((m + 1 : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ m * ∏ j ∈ Finset.Icc 1 m, (1 - (q : ℚ) / (j : ℚ))) by ring,
      ← ih (by omega)]
    have hstep := Nat.choose_succ_right_eq (q - 1) m
    have hsub : q - 1 - m = q - (m + 1) := by omega
    rw [hsub] at hstep
    have hq : (Nat.choose (q - 1) m : ℚ) * ((q : ℚ) - ((m : ℚ) + 1)) =
        (Nat.choose (q - 1) (m + 1) : ℚ) * ((m : ℚ) + 1) := by
      have hcast : ((q - (m + 1) : ℕ) : ℚ) = (q : ℚ) - ((m : ℚ) + 1) := by
        rw [Nat.cast_sub (by omega : m + 1 ≤ q), Nat.cast_add, Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hstep.symm
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm1
    push_cast
    field_simp
    linarith

/-! ### Section 3: Closed-form factor identity and congruence `W ≡ 3` -/

private def closedFactor (M : ℕ) : ℚ :=
  let q : ℕ := 3 * M + 1
  (Nat.choose (q - 1) M : ℚ) *
    (4 * (Nat.choose (q + 2 * M) (2 * M) : ℚ) -
      ((Nat.choose (2 * q) q : ℚ) / 2) * (Nat.choose (2 * q + 2 * M) (2 * M) : ℚ) /
        (Nat.choose (q + M) M : ℚ) +
      4 * ((-1 : ℚ) ^ M - 1) * (Nat.choose (q + M) M : ℚ))

private lemma closed_part_eq_eight_q_mul_closedFactor (M : ℕ) :
    let q : ℕ := 3 * M + 1
    (4 * (2 * (M : ℚ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℚ)) *
      (4 * (Nat.choose (5 * M + 1) M : ℚ) - (Nat.choose (8 * M + 1) (4 * M) : ℚ) +
        4 * ((-1 : ℚ) ^ M - 1) * (Nat.choose (2 * M) M : ℚ)) =
      8 * (q : ℚ) * closedFactor M := by
  intro q
  have hfac : ∀ n k : ℕ, k ≤ n →
      (Nat.choose n k : ℚ) =
        (Nat.factorial n : ℚ) / ((Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ)) := by
    intro n k hle
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have h1 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : (Nat.factorial (n - k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    have hq : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by exact_mod_cast h
    linarith
  have hpref : 4 * (2 * (M : ℚ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℚ) =
      8 * (Nat.factorial (q + M) : ℚ) / ((Nat.factorial (2 * M) : ℚ) ^ 2) := by
    have h1q : (2 * (M : ℚ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℚ) =
        2 * (4 * (M : ℚ) + 1) * (Nat.choose (4 * M) (2 * M) : ℚ) := by
      have hc := choose_central_step (2 * M)
      rw [show 2 * (2 * M + 1) = 4 * M + 2 by omega, show 2 * (2 * M) = 4 * M by omega] at hc
      have hcq : (((2 * M : ℕ) : ℚ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℚ) =
          2 * (2 * ((2 * M : ℕ) : ℚ) + 1) * (Nat.choose (4 * M) (2 * M) : ℚ) := by
        exact_mod_cast hc
      push_cast at hcq; linarith
    have hqm : q + M = 4 * M + 1 := by omega
    rw [mul_assoc, h1q, hfac (4 * M) (2 * M) (by omega),
      show 4 * M - 2 * M = 2 * M by omega, hqm, Nat.factorial_succ (4 * M)]
    have hf2 : (Nat.factorial (2 * M) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * M))
    push_cast
    field_simp
    ring
  have h8m : (Nat.choose (8 * M + 1) (4 * M) : ℚ) =
      (Nat.choose (2 * q + 2 * M) (q + M) : ℚ) / 2 := by
    have hc := choose_two_mul_eq_two_mul (4 * M + 1) (by omega)
    have ha : 2 * (4 * M + 1) = 2 * q + 2 * M := by omega
    have hb : 2 * (4 * M + 1) - 1 = 8 * M + 1 := by omega
    have hd : q + M = 4 * M + 1 := by omega
    rw [hb, ha, Nat.add_sub_cancel, ← hd] at hc
    have hcq : (Nat.choose (2 * q + 2 * M) (q + M) : ℚ) =
        2 * (Nat.choose (8 * M + 1) (4 * M) : ℚ) := by exact_mod_cast hc
    linarith
  have hqf : (Nat.factorial q : ℚ) = (q : ℚ) * (Nat.factorial (q - 1) : ℚ) := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq1, Nat.factorial_succ]
    have hcast : ((q - 1 : ℕ) : ℚ) + 1 = (q : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
    push_cast
    rw [hcast]
  have fnz : ∀ k : ℕ, (Nat.factorial k : ℚ) ≠ 0 :=
    fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hqnz : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold closedFactor
  dsimp only
  have h5m : 5 * M + 1 = q + 2 * M := by omega
  rw [hpref, h8m, h5m]
  rw [hfac (q + 2 * M) M (by omega), show q + 2 * M - M = q + M by omega,
    hfac (2 * q + 2 * M) (q + M) (by omega), show 2 * q + 2 * M - (q + M) = q + M by omega,
    hfac (2 * M) M (by omega), show 2 * M - M = M by omega,
    hfac (q - 1) M (by omega), show q - 1 - M = 2 * M by omega,
    hfac (q + 2 * M) (2 * M) (by omega), show q + 2 * M - 2 * M = q by omega,
    hfac (2 * q) q (by omega), show 2 * q - q = q by omega,
    hfac (2 * q + 2 * M) (2 * M) (by omega), show 2 * q + 2 * M - 2 * M = 2 * q by omega,
    hfac (q + M) M (by omega), show q + M - M = q by omega]
  have hfM := fnz M
  have hf2M := fnz (2 * M)
  have hfq1 := fnz (q - 1)
  have hfq := fnz q
  have hf2q := fnz (2 * q)
  have hfqM := fnz (q + M)
  have hfq2M := fnz (q + 2 * M)
  have hf2q2M := fnz (2 * q + 2 * M)
  rw [hqf]
  field_simp

/-- Sum of `1 / r ^ 2` for `1 ≤ r ≤ p - 1` vanishes modulo `p` for every prime `p ≥ 5`. -/
private lemma genHarmonic_two_mod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPadicZeroMod p 1 (genHarmonic 2 (p - 1)) := by
  -- In `ZMod p`, `∑_{r : (ZMod p)ˣ} (r⁻¹)^2` is invariant under `r ↦ 2 * r`, giving `3 * S = 0`.
  have : Fact p.Prime := ⟨hp⟩
  set S : ℚ := genHarmonic 2 (p - 1)
  have hden : ∀ r ∈ Finset.Icc 1 (p - 1), IsPadicZeroMod p 0 ((1 : ℚ) / (r : ℚ) ^ 2) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [one_div, ← Int.cast_natCast, ← Int.cast_pow]
    refine isPadicZeroMod_inv_of_coprime p ((r : ℤ) ^ 2) (pow_ne_zero 2 (by omega)) ?_
    refine (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr ?_)).pow_right
    exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega)
  have hS0 : IsPadicZeroMod p 0 S := isPadicZeroMod_sum p 0 _ _ hden
  have hcop : Nat.Coprime p S.den := hS0.1
  refine ⟨hcop, ?_⟩
  rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hd_unit : (S.den : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hd)
  -- Define `castMod : ℚ → ZMod p` on `p`-integral rationals via `(x.num : ZMod p) * (x.den)⁻¹`.
  have hsum_zmod : (S.num : ZMod p) * (S.den : ZMod p)⁻¹ =
      ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p) ^ 2)⁻¹ := by
    have hmul : (S.num : ℚ) =
        (S.den : ℚ) * ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (r : ℚ) ^ 2 := by
      have hd : (S.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.den_nz
      have h1 : (S.num : ℚ) = S * (S.den : ℚ) := (div_eq_iff hd).mp S.num_div_den
      rw [h1, mul_comm]; rfl
    -- Clear denominators using `((p - 1)!) ^ 2`.
    set F : ℕ := Nat.factorial (p - 1) ^ 2
    have hF_ne : (F : ZMod p) ≠ 0 := by
      simp only [F, Nat.cast_pow]
      refine pow_ne_zero 2 ?_
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact mt (Nat.rec (motive := fun k => p ∣ k.factorial → p ≤ k) (fun h => absurd h hp.not_dvd_one) (fun m ih h => (hp.dvd_mul.mp (Nat.factorial_succ m ▸ h)).elim (Nat.le_of_dvd (Nat.succ_pos m)) (fun h' => (ih h').trans (Nat.le_succ m))) (p - 1)) (by have := hp.two_le; omega)
    have hterm_int : ∀ r ∈ Finset.Icc 1 (p - 1), ∃ m : ℕ, F = r ^ 2 * m := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rcases Nat.dvd_factorial hr.1 hr.2 with ⟨c, hc⟩
      exact ⟨c ^ 2, by simp only [F, hc]; ring⟩
    have hFz : (S.num * (F : ℤ) : ℤ) =
        (S.den : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), ((F / r ^ 2 : ℕ) : ℤ) := by
      have hFq : (S.num : ℚ) * (F : ℚ) =
          (S.den : ℚ) * ∑ r ∈ Finset.Icc 1 (p - 1), ((F / r ^ 2 : ℕ) : ℚ) := by
        rw [hmul, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rcases hterm_int r hr with ⟨m, hm⟩
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr0 : 0 < r ^ 2 := pow_pos (by omega) 2
        have hdiv : F / r ^ 2 = m := by rw [hm, Nat.mul_div_cancel_left m hr0]
        rw [hdiv, hm]
        have hrq : (r : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hr0.ne'
        push_cast; field_simp
      have hFq' : ((S.num * (F : ℤ) : ℤ) : ℚ) =
          (((S.den : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1), ((F / r ^ 2 : ℕ) : ℤ) : ℤ) : ℚ) := by
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] using hFq
      exact_mod_cast hFq'
    have hmod : (S.num : ZMod p) * (F : ZMod p) =
        (S.den : ZMod p) * ∑ r ∈ Finset.Icc 1 (p - 1), ((F / r ^ 2 : ℕ) : ZMod p) := by
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] using
        congrArg (fun z : ℤ => (z : ZMod p)) hFz
    have hrhs : (∑ r ∈ Finset.Icc 1 (p - 1), ((F / r ^ 2 : ℕ) : ZMod p)) =
        (F : ZMod p) * ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rcases hterm_int r hr with ⟨m, hm⟩
      rw [Finset.mem_Icc] at hr
      have hr0 : 0 < r ^ 2 := pow_pos (by omega) 2
      have hdiv : F / r ^ 2 = m := by rw [hm, Nat.mul_div_cancel_left m hr0]
      have hrz : (r : ZMod p) ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 ?_
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega)
      rw [hdiv, hm]
      push_cast
      rw [mul_comm ((r : ZMod p) ^ 2) (m : ZMod p), mul_assoc, mul_inv_cancel₀ hrz, mul_one]
    rw [hrhs] at hmod
    have hcancel : (S.num : ZMod p) =
        (S.den : ZMod p) * ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p) ^ 2)⁻¹ := by
      apply mul_right_cancel₀ hF_ne
      rw [hmod]
      ring
    rw [hcancel, mul_comm (S.den : ZMod p), mul_assoc, mul_inv_cancel₀ hd_unit, mul_one]
  set T : ZMod p := ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p) ^ 2)⁻¹
  have hTz : T = ∑ x : ZMod p, (x ^ 2)⁻¹ := by
    have hbij : ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p) ^ 2)⁻¹ =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hr.1 (by omega)
      · intro r1 hr1 r2 hr2 heq
        rw [Finset.mem_Icc] at hr1 hr2
        have h1 : r1 % p = r1 := Nat.mod_eq_of_lt (by omega)
        have h2 : r2 % p = r2 := Nat.mod_eq_of_lt (by omega)
        rw [← h1, ← h2, ← ZMod.val_natCast, ← ZMod.val_natCast, heq]
      · intro x hx
        rw [Finset.mem_erase] at hx
        have hv0 : x.val ≠ 0 := fun h => hx.1 ((ZMod.val_eq_zero x).mp h)
        have hvp : x.val < p := x.val_lt
        exact ⟨x.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val x⟩
    simp only [T, hbij]
    have h0 : (((0 : ZMod p) ^ 2)⁻¹ : ZMod p) = 0 := by simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, inv_zero]
    rw [← Finset.add_sum_erase Finset.univ (fun x : ZMod p => (x ^ 2)⁻¹) (Finset.mem_univ 0),
      h0, zero_add]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) (by omega : 2 < p)
  have h4T : (4 : ZMod p)⁻¹ * T = T := by
    rw [hTz, Finset.mul_sum]
    let e2 : ZMod p ≃ ZMod p :=
      { toFun := fun x => 2 * x
        invFun := fun x => (2 : ZMod p)⁻¹ * x
        left_inv := fun x => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
        right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul] }
    exact Fintype.sum_equiv e2 _ _ fun x => by
      simp only [e2, Equiv.coe_fn_mk, mul_pow, mul_inv_rev]
      rw [show (2 : ZMod p) ^ 2 = 4 by norm_num, mul_comm]
  have h3T : (3 : ZMod p) * T = 0 := by
    have h4ne : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = ((4 : ℕ) : ZMod p) from rfl, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < 4) (by omega : 4 < p)
    have h := congrArg ((4 : ZMod p) * ·) h4T
    rw [← mul_assoc, mul_inv_cancel₀ h4ne, one_mul] at h
    calc
      (3 : ZMod p) * T = (4 : ZMod p) * T - T := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have h3ne : (3 : ZMod p) ≠ 0 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) from rfl, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < 3) (by omega : 3 < p)
  have hT0 : T = 0 := (mul_eq_zero.mp h3T).resolve_left h3ne
  rw [hT0] at hsum_zmod
  have hnum0 : (S.num : ZMod p) = 0 :=
    (mul_eq_zero.mp hsum_zmod).resolve_right (inv_ne_zero hd_unit)
  simpa only [pow_one] using hnum0

/-- Sum of `1 / r ^ 3` for `1 ≤ r ≤ p - 1` vanishes modulo `p` for every prime `p ≥ 5`. -/
private lemma genHarmonic_three_mod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPadicZeroMod p 1 (genHarmonic 3 (p - 1)) := by
  -- Pair `r` with `p - r`: `1/r^3 + 1/(p - r)^3 = p * (p^2 - 3*p*r + 3*r^2) / (r^3 * (p - r)^3)`.
  have h2 : 2 * genHarmonic 3 (p - 1) =
      ∑ r ∈ Finset.Icc 1 (p - 1),
        ((1 : ℚ) / (r : ℚ) ^ 3 + (1 : ℚ) / (((p - r : ℕ) : ℚ)) ^ 3) := by
    unfold genHarmonic
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    refine (Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r1 hr1 r2 hr2 h; rw [Finset.mem_Icc] at hr1 hr2; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum : IsPadicZeroMod p 1 (2 * genHarmonic 3 (p - 1)) := by
    rw [h2]
    refine isPadicZeroMod_sum p 1 _ _ fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hsub : ((p - r : ℕ) : ℚ) = (p : ℚ) - (r : ℚ) := Nat.cast_sub (by omega)
    rw [hsub]
    rw [isPadicZeroMod_iff]
    set num : ℤ := (p : ℤ) ^ 2 - 3 * (p : ℤ) * (r : ℤ) + 3 * (r : ℤ) ^ 2
    set den : ℤ := (r : ℤ) ^ 3 * ((p : ℤ) - (r : ℤ)) ^ 3
    have hcop_r : IsCoprime (p : ℤ) (r : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.1 (by omega)))
    have hcop_pr : IsCoprime (p : ℤ) ((p : ℤ) - (r : ℤ)) := by
      have : ((p : ℤ) - (r : ℤ)) = ((p - r : ℕ) : ℤ) := by omega
      rw [this]
      exact Nat.isCoprime_iff_coprime.mpr
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    refine ⟨num, den, ?_, hcop_r.pow_right.mul_right hcop_pr.pow_right, ?_⟩
    · refine mul_ne_zero (pow_ne_zero 3 (by omega)) (pow_ne_zero 3 (by omega))
    · have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hprq : (p : ℚ) - (r : ℚ) ≠ 0 := by
        have : (r : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : r < p)
        linarith
      simp only [num, den, pow_one]
      push_cast
      field_simp
      ring
  have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
  have := isPadicZeroMod_mul hinv2 hsum
  simpa only [zero_add, inv_mul_cancel_left₀ (by norm_num : (2 : ℚ) ≠ 0)] using this

/-- Prime-power harmonic sums `h_d = ∑_{j = 1}^{q - 1} (q / j) ^ d` for `q = p ^ a`, `p ≥ 5`:
`h_2 ≡ 0 (mod p ^ 3)`, `h_3 ≡ 0 (mod p ^ 4)`, and `h_1 ≡ -h_2 / 2 (mod p ^ 4)`. -/
private lemma prime_pow_harmonic_relations {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 1 ≤ a) :
    let q : ℕ := p ^ a
    let h1 : ℚ := ∑ j ∈ Finset.Icc 1 (q - 1), (q : ℚ) / (j : ℚ)
    let h2 : ℚ := ∑ j ∈ Finset.Icc 1 (q - 1), ((q : ℚ) / (j : ℚ)) ^ 2
    let h3 : ℚ := ∑ j ∈ Finset.Icc 1 (q - 1), ((q : ℚ) / (j : ℚ)) ^ 3
    IsPadicZeroMod p 3 h2 ∧ IsPadicZeroMod p 4 h3 ∧ IsPadicZeroMod p 4 (h1 + h2 / 2) := by
  intro q h1 h2 h3
  have hq_pos : 1 ≤ q := Nat.one_le_pow a p hp.pos
  have hterm1 : ∀ j ∈ Finset.Icc 1 (q - 1), IsPadicZeroMod p 1 ((q : ℚ) / (j : ℚ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact isPadicZeroMod_q_div_nat hp j hj.1 (by omega)
  have hterm_nonmult : ∀ j ∈ Finset.Icc 1 (q - 1), ¬ p ^ (a - 1) ∣ j →
      IsPadicZeroMod p 2 ((q : ℚ) / (j : ℚ)) := by
    intro j hj hnd
    rw [Finset.mem_Icc] at hj
    have hj0 : j ≠ 0 := by omega
    set v : ℕ := j.factorization p
    rcases Nat.ordProj_dvd j p with ⟨u, hu⟩
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; omega
    have hcop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr fun hpu => by
      rcases hpu with ⟨w, rfl⟩
      have hle := (hp.pow_dvd_iff_le_factorization hj0).mp ⟨w, by rw [hu, pow_succ, mul_assoc]⟩
      omega
    have hv : v + 2 ≤ a := by
      by_contra hlt
      have hge : a - 1 ≤ v := by omega
      exact hnd ((Nat.pow_dvd_pow p hge).trans ⟨u, hu⟩)
    rw [isPadicZeroMod_iff]
    refine ⟨((p ^ (a - v - 2) : ℕ) : ℤ), (u : ℤ), by omega,
      Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
    have hpv : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
    have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    have hexp : a = 2 + (a - v - 2) + v := by omega
    change ((p ^ a : ℕ) : ℚ) / (j : ℚ) = _
    rw [hu]
    conv_lhs => rw [hexp, pow_add, pow_add]
    simp only [v]; push_cast; field_simp
  -- 1. `h2 ≡ p^2 * H_{p - 1}^{(2)} ≡ 0 (mod p^3)`
  have hh2 : IsPadicZeroMod p 3 h2 := by
    have hsplit : h2 =
        (∑ j ∈ (Finset.Icc 1 (q - 1)).filter (fun j => p ^ (a - 1) ∣ j),
          ((q : ℚ) / (j : ℚ)) ^ 2) +
        (∑ j ∈ (Finset.Icc 1 (q - 1)).filter (fun j => ¬ p ^ (a - 1) ∣ j),
          ((q : ℚ) / (j : ℚ)) ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    refine isPadicZeroMod_add ?_ ?_
    · have hbij : (∑ j ∈ (Finset.Icc 1 (q - 1)).filter (fun j => p ^ (a - 1) ∣ j),
          ((q : ℚ) / (j : ℚ)) ^ 2) = (p : ℚ) ^ 2 * genHarmonic 2 (p - 1) := by
        unfold genHarmonic
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j / p ^ (a - 1)) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj.2 with ⟨r, rfl⟩
          have hpa : 0 < p ^ (a - 1) := pow_pos hp.pos _
          rw [Nat.mul_div_cancel_left r hpa, Finset.mem_Icc]
          have hqeq : p ^ (a - 1) * p = q := by
            simp only [q, ← pow_succ, show a - 1 + 1 = a by omega]
          refine ⟨?_, ?_⟩
          · by_contra h0; have hr0 : r = 0 := by omega
            simp only [hr0, mul_zero] at hj; omega
          · by_contra hge; have hrp : p ≤ r := by omega
            have : q ≤ p ^ (a - 1) * r := hqeq ▸ Nat.mul_le_mul_left _ hrp
            omega
        · intro j1 hj1 j2 hj2 heq
          simp only [Finset.mem_filter] at hj1 hj2
          rw [← Nat.mul_div_cancel' hj1.2, ← Nat.mul_div_cancel' hj2.2, heq]
        · intro r hr
          rw [Finset.mem_Icc] at hr
          have hpa : 0 < p ^ (a - 1) := pow_pos hp.pos _
          have hqeq : p ^ (a - 1) * p = q := by
            simp only [q, ← pow_succ, show a - 1 + 1 = a by omega]
          have hlt : p ^ (a - 1) * r < q := hqeq ▸ (Nat.mul_lt_mul_left hpa).mpr (by omega)
          have hge : 1 ≤ p ^ (a - 1) * r := Nat.mul_pos hpa hr.1
          exact ⟨p ^ (a - 1) * r,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, by omega⟩, dvd_mul_right _ _⟩,
            Nat.mul_div_cancel_left r hpa⟩
        · intro j hj
          simp only [Finset.mem_filter] at hj
          rcases hj.2 with ⟨r, rfl⟩
          have hpa : 0 < p ^ (a - 1) := pow_pos hp.pos _
          rw [Nat.mul_div_cancel_left r hpa]
          have hqeq : (q : ℚ) = (p : ℚ) ^ (a - 1) * (p : ℚ) := by
            simp only [q, Nat.cast_pow, ← pow_succ, show a - 1 + 1 = a by omega]
          have hpaq : (p : ℚ) ^ (a - 1) ≠ 0 := by positivity
          rw [hqeq]
          push_cast
          field_simp
      rw [hbij]
      have hp2 : IsPadicZeroMod p 2 ((p : ℚ) ^ 2) := by
        rw [← Int.cast_natCast, ← Int.cast_pow]
        exact isPadicZeroMod_intCast p 2 ((p : ℤ) ^ 2) (dvd_refl _)
      exact isPadicZeroMod_mul hp2 (genHarmonic_two_mod_p hp hp5)
    · refine isPadicZeroMod_mono (by omega : 3 ≤ 4) (isPadicZeroMod_sum p 4 _ _ fun j hj => ?_)
      simp only [Finset.mem_filter] at hj
      simpa only [show 2 * 2 = 4 from rfl] using
        isPadicZeroMod_pow 2 (hterm_nonmult j hj.1 hj.2)
  -- Helper: geometric-series identity `q / (q - j) = -(q / j) / (1 - q / j)` modulo `p^4`
  have hreflect : ∀ j ∈ Finset.Icc 1 (q - 1),
      let u : ℚ := (q : ℚ) / (j : ℚ)
      IsPadicZeroMod p 4 ((q : ℚ) / ((q - j : ℕ) : ℚ) - (-u - u ^ 2 - u ^ 3)) := by
    intro j hj u
    rw [Finset.mem_Icc] at hj
    have hu1 : IsPadicZeroMod p 1 u := hterm1 j (Finset.mem_Icc.mpr hj)
    have hsub : ((q - j : ℕ) : ℚ) = (q : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hqjq : (q : ℚ) - (j : ℚ) ≠ 0 := by
      have : (j : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : j < q)
      linarith
    have h1mu : 1 - u ≠ 0 := by
      simp only [u]
      intro h0
      have : (j : ℚ) = (q : ℚ) := by field_simp at h0; linarith
      exact hqjq (by linarith)
    have hid : (q : ℚ) / ((q - j : ℕ) : ℚ) - (-u - u ^ 2 - u ^ 3) =
        -(1 + (-u))⁻¹ * u ^ 4 := by
      have h1mu' : (j : ℚ) - (q : ℚ) ≠ 0 := fun h => hqjq (by linarith)
      have h1mu2 : 1 + -((q : ℚ) / (j : ℚ)) = ((j : ℚ) - (q : ℚ)) / (j : ℚ) := by
        field_simp; ring
      rw [hsub]; simp only [u]; rw [h1mu2, inv_div]; field_simp; ring
    rw [hid]
    have hinv : IsPadicZeroMod p 0 (-(1 + (-u))⁻¹) :=
      isPadicZeroMod_neg (isPadicZeroMod_inv_one_add p hp (isPadicZeroMod_neg hu1))
    have hu4 : IsPadicZeroMod p 4 (u ^ 4) := by
      simpa only [show 4 * 1 = 4 from rfl] using isPadicZeroMod_pow 4 hu1
    simpa only [zero_add] using isPadicZeroMod_mul hinv hu4
  have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
  -- 2. `2 * h3 = ∑ ((q/j)^3 + (q/(q-j))^3) ≡ 0 (mod p^4)`
  have hh3 : IsPadicZeroMod p 4 h3 := by
    have h2h3 : 2 * h3 = ∑ j ∈ Finset.Icc 1 (q - 1),
        (((q : ℚ) / (j : ℚ)) ^ 3 + ((q : ℚ) / ((q - j : ℕ) : ℚ)) ^ 3) := by
      simp only [h3, Finset.sum_add_distrib, two_mul]
      congr 1
      refine (Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨q - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hsum : IsPadicZeroMod p 4 (2 * h3) := by
      rw [h2h3]
      refine isPadicZeroMod_sum p 4 _ _ fun j hj => ?_
      set u : ℚ := (q : ℚ) / (j : ℚ)
      set v : ℚ := (q : ℚ) / ((q - j : ℕ) : ℚ)
      have hu1 : IsPadicZeroMod p 1 u := hterm1 j hj
      have hv1 : IsPadicZeroMod p 1 v := by
        rw [Finset.mem_Icc] at hj
        exact hterm1 (q - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have huv : IsPadicZeroMod p 2 (u + v) := by
        have hr := isPadicZeroMod_mono (by omega : 2 ≤ 4) (hreflect j hj)
        have hrew : u + v = (v - (-u - u ^ 2 - u ^ 3)) - u ^ 2 - u ^ 3 := by ring
        rw [hrew]
        have hu2 : IsPadicZeroMod p 2 (u ^ 2) := by
          simpa only [show 2 * 1 = 2 from rfl] using isPadicZeroMod_pow 2 hu1
        have hu3 : IsPadicZeroMod p 2 (u ^ 3) := isPadicZeroMod_mono (by omega : 2 ≤ 3)
          (by simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hu1)
        exact isPadicZeroMod_sub (isPadicZeroMod_sub hr hu2) hu3
      have hfac : u ^ 3 + v ^ 3 = (u + v) * (u ^ 2 - u * v + v ^ 2) := by ring
      rw [hfac]
      have hquad : IsPadicZeroMod p 2 (u ^ 2 - u * v + v ^ 2) := by
        have ha : IsPadicZeroMod p 2 (u ^ 2) := (by rw [sq]; exact isPadicZeroMod_mul hu1 hu1)
        have hb : IsPadicZeroMod p 2 (u * v) := isPadicZeroMod_mul hu1 hv1
        have hc : IsPadicZeroMod p 2 (v ^ 2) := (by rw [sq]; exact isPadicZeroMod_mul hv1 hv1)
        exact isPadicZeroMod_add (isPadicZeroMod_sub ha hb) hc
      exact isPadicZeroMod_mul huv hquad
    simpa only [zero_add, inv_mul_cancel_left₀ (by norm_num : (2 : ℚ) ≠ 0)] using
      isPadicZeroMod_mul hinv2 hsum
  -- 3. `2 * h1 = ∑ (q/j + q/(q-j)) ≡ -h2 - h3 ≡ -h2 (mod p^4)`
  have hh1 : IsPadicZeroMod p 4 (h1 + h2 / 2) := by
    have h2h1 : 2 * h1 + h2 + h3 = ∑ j ∈ Finset.Icc 1 (q - 1),
        ((q : ℚ) / ((q - j : ℕ) : ℚ) -
          (-((q : ℚ) / (j : ℚ)) - ((q : ℚ) / (j : ℚ)) ^ 2 - ((q : ℚ) / (j : ℚ)) ^ 3)) := by
      have href : ∑ j ∈ Finset.Icc 1 (q - 1), (q : ℚ) / ((q - j : ℕ) : ℚ) = h1 := by
        exact Finset.sum_bij (fun j _ => q - j)
          (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun j1 hj1 j2 hj2 h => by rw [Finset.mem_Icc] at hj1 hj2; omega)
          (fun j hj => by rw [Finset.mem_Icc] at hj; exact
            ⟨q - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ => rfl)
      have hpt : ∀ j ∈ Finset.Icc 1 (q - 1),
          (q : ℚ) / ((q - j : ℕ) : ℚ) -
            (-((q : ℚ) / (j : ℚ)) - ((q : ℚ) / (j : ℚ)) ^ 2 - ((q : ℚ) / (j : ℚ)) ^ 3) =
          (q : ℚ) / ((q - j : ℕ) : ℚ) + (q : ℚ) / (j : ℚ) +
            ((q : ℚ) / (j : ℚ)) ^ 2 + ((q : ℚ) / (j : ℚ)) ^ 3 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_add_distrib, href]
      simp only [h1, h2, h3]
      ring
    have hsum : IsPadicZeroMod p 4 (2 * h1 + h2) := by
      have htot : IsPadicZeroMod p 4 (2 * h1 + h2 + h3) := by
        rw [h2h1]
        exact isPadicZeroMod_sum p 4 _ _ hreflect
      simpa only [add_sub_cancel_right] using isPadicZeroMod_sub htot hh3
    have := isPadicZeroMod_mul hinv2 hsum
    have hrew : (2 : ℚ)⁻¹ * (2 * h1 + h2) = h1 + h2 / 2 := by ring
    simpa only [zero_add, hrew] using this
  exact ⟨hh2, hh3, hh1⟩

/-- Odd-prime closed-form congruence: for every prime `p ≥ 5` and `a ≥ 1` with `p ^ a = 3 * M + 1`,
`closedFactor M ≡ 3 (mod p ^ 4)`. -/
private lemma closedFactor_mod_p4_odd {p a M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 1 ≤ a)
    (hq : p ^ a = 3 * M + 1) :
    IsPadicZeroMod p 4 (closedFactor M - 3) := by
  set q : ℕ := 3 * M + 1
  have hqpa : q = p ^ a := hq.symm
  have hM_even : Even M := by
    have hq_odd : Odd q := hqpa ▸ (hp.odd_of_ne_two (by omega)).pow
    rcases hq_odd with ⟨t, ht⟩
    exact ⟨t - M, by omega⟩
  have hM_pos : 1 ≤ M := by
    have : 5 ≤ q := hqpa ▸ le_trans hp5 (Nat.le_self_pow (by omega) p)
    omega
  set s1 : ℚ := ∑ j ∈ Finset.Icc 1 M, (q : ℚ) / (j : ℚ)
  set s2 : ℚ := ∑ j ∈ Finset.Icc 1 M, ((q : ℚ) / (j : ℚ)) ^ 2
  set s3 : ℚ := ∑ j ∈ Finset.Icc 1 M, ((q : ℚ) / (j : ℚ)) ^ 3
  set t1 : ℚ := ∑ j ∈ Finset.Icc 1 (2 * M), (q : ℚ) / (j : ℚ)
  set t2 : ℚ := ∑ j ∈ Finset.Icc 1 (2 * M), ((q : ℚ) / (j : ℚ)) ^ 2
  set t3 : ℚ := ∑ j ∈ Finset.Icc 1 (2 * M), ((q : ℚ) / (j : ℚ)) ^ 3
  set h1 : ℚ := ∑ j ∈ Finset.Icc 1 (q - 1), (q : ℚ) / (j : ℚ)
  set h2 : ℚ := ∑ j ∈ Finset.Icc 1 (q - 1), ((q : ℚ) / (j : ℚ)) ^ 2
  set h3 : ℚ := ∑ j ∈ Finset.Icc 1 (q - 1), ((q : ℚ) / (j : ℚ)) ^ 3
  have hterm : ∀ j ∈ Finset.Icc 1 (q - 1), IsPadicZeroMod p 1 ((q : ℚ) / (j : ℚ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [hqpa]
    exact isPadicZeroMod_q_div_nat hp j hj.1 (by omega)
  have hs1 : IsPadicZeroMod p 1 s1 :=
    isPadicZeroMod_sum p 1 _ _ fun j hj =>
      hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  have hs2 : IsPadicZeroMod p 2 s2 :=
    isPadicZeroMod_sum p 2 _ _ fun j hj => by
      have h1j := hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
      exact (by rw [sq]; exact isPadicZeroMod_mul h1j h1j)
  have hs3 : IsPadicZeroMod p 3 s3 :=
    isPadicZeroMod_sum p 3 _ _ fun j hj => by
      have h1j := hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
      simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 h1j
  have ⟨hh2, hh3, hh1⟩ :
      IsPadicZeroMod p 3 h2 ∧ IsPadicZeroMod p 4 h3 ∧ IsPadicZeroMod p 4 (h1 + h2 / 2) := by
    have hr := prime_pow_harmonic_relations hp hp5 ha
    simpa only [← hqpa] using hr
  have hh1_3 : IsPadicZeroMod p 3 h1 := by
    have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
      isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
    have hh2_half : IsPadicZeroMod p 3 (h2 / 2) := by
      rw [div_eq_inv_mul]
      simpa only [zero_add] using isPadicZeroMod_mul hinv2 hh2
    simpa only [add_sub_cancel_right] using
      isPadicZeroMod_sub (isPadicZeroMod_mono (by omega : 3 ≤ 4) hh1) hh2_half
  -- Split `[1, q - 1] = [1, 2*M] ⊔ [2*M + 1, 3*M]` and substitute `j = q - i` (`1 ≤ i ≤ M`).
  have htail_split : ∀ f : ℕ → ℚ,
      ∑ j ∈ Finset.Icc 1 (q - 1), f j =
        (∑ j ∈ Finset.Icc 1 (2 * M), f j) + ∑ i ∈ Finset.Icc 1 M, f (q - i) := by
    intro f
    have hdisj : Disjoint (Finset.Icc 1 (2 * M)) (Finset.Icc (2 * M + 1) (q - 1)) :=
      Finset.disjoint_left.mpr fun k h1k h2k => by
        rw [Finset.mem_Icc] at h1k h2k; omega
    have hunion : Finset.Icc 1 (q - 1) =
        Finset.Icc 1 (2 * M) ∪ Finset.Icc (2 * M + 1) (q - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨q - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have : q - (q - j) = j := by omega
      rw [this]
  have hqi_approx : ∀ i ∈ Finset.Icc 1 M,
      let u : ℚ := (q : ℚ) / (i : ℚ)
      IsPadicZeroMod p 4 ((q : ℚ) / ((q - i : ℕ) : ℚ) - (-u - u ^ 2 - u ^ 3)) ∧
      IsPadicZeroMod p 4 (((q : ℚ) / ((q - i : ℕ) : ℚ)) ^ 2 - (u ^ 2 + 2 * u ^ 3)) ∧
      IsPadicZeroMod p 4 (((q : ℚ) / ((q - i : ℕ) : ℚ)) ^ 3 - (-u ^ 3)) := by
    intro i hi u
    rw [Finset.mem_Icc] at hi
    have hu1 : IsPadicZeroMod p 1 u := hterm i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    have hu4 : IsPadicZeroMod p 4 (u ^ 4) := by
      simpa only [show 4 * 1 = 4 from rfl] using isPadicZeroMod_pow 4 hu1
    have hinv : IsPadicZeroMod p 0 ((1 + (-u))⁻¹) :=
      isPadicZeroMod_inv_one_add p hp (isPadicZeroMod_neg hu1)
    have hinv2 : IsPadicZeroMod p 0 (((1 + (-u))⁻¹) ^ 2) := by
      rw [sq]; exact isPadicZeroMod_mul hinv hinv
    have hinv3 : IsPadicZeroMod p 0 (((1 + (-u))⁻¹) ^ 3) := by
      rw [pow_succ]; exact isPadicZeroMod_mul hinv2 hinv
    have hsub : ((q - i : ℕ) : ℚ) = (q : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
    have hiq : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    have hqiq : (q : ℚ) - (i : ℚ) ≠ 0 := by
      have : (i : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : i < q)
      linarith
    have h1mu : 1 + (-u) ≠ 0 := by
      simp only [u]; intro h0; have : (i : ℚ) = (q : ℚ) := by field_simp at h0; linarith
      exact hqiq (by linarith)
    have hv : (q : ℚ) / ((q - i : ℕ) : ℚ) = -u * (1 + (-u))⁻¹ := by
      have h1mu2 : 1 + -((q : ℚ) / (i : ℚ)) = ((i : ℚ) - (q : ℚ)) / (i : ℚ) := by
        field_simp; ring
      have hiq' : (i : ℚ) - (q : ℚ) ≠ 0 := fun h => hqiq (by linarith)
      rw [hsub]; simp only [u]; rw [h1mu2, inv_div]; field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · have hid : -u * (1 + (-u))⁻¹ - (-u - u ^ 2 - u ^ 3) = -(1 + (-u))⁻¹ * u ^ 4 := by
        field_simp; ring
      rw [hv, hid]
      simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_neg hinv) hu4
    · have hid : (-u * (1 + (-u))⁻¹) ^ 2 - (u ^ 2 + 2 * u ^ 3) =
          ((1 + (-u))⁻¹) ^ 2 * (3 - 2 * u) * u ^ 4 := by field_simp; ring
      rw [hv, hid]
      have h32 : IsPadicZeroMod p 0 (3 - 2 * u) :=
        isPadicZeroMod_sub (isPadicZeroMod_ofNat p 3)
          (isPadicZeroMod_mul (isPadicZeroMod_ofNat p 2)
            (isPadicZeroMod_mono (Nat.zero_le 1) hu1))
      simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_mul hinv2 h32) hu4
    · have hid : (-u * (1 + (-u))⁻¹) ^ 3 - (-u ^ 3) =
          ((1 + (-u))⁻¹) ^ 3 * (-3 + 3 * u - u ^ 2) * u ^ 4 := by field_simp; ring
      rw [hv, hid]
      have hu0 : IsPadicZeroMod p 0 u := isPadicZeroMod_mono (by omega) hu1
      have hpol : IsPadicZeroMod p 0 (-3 + 3 * u - u ^ 2) :=
        isPadicZeroMod_sub
          (isPadicZeroMod_add (isPadicZeroMod_neg_ofNat p 3)
            (isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) hu0))
          ((by rw [sq]; exact isPadicZeroMod_mul hu0 hu0))
      simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_mul hinv3 hpol) hu4
  -- Deduce `t1 ≡ s1 + s2 + s3 - h2/2`, `t2 ≡ h2 - s2 - 2*s3`, `t3 ≡ s3` (mod `p^4`).
  set t1' : ℚ := s1 + s2 + s3 - h2 / 2
  set t2' : ℚ := h2 - s2 - 2 * s3
  have ht1 : IsPadicZeroMod p 4 (t1 - t1') := by
    have hsp := htail_split (fun j => (q : ℚ) / (j : ℚ))
    have hd : IsPadicZeroMod p 4
        ((∑ i ∈ Finset.Icc 1 M, (q : ℚ) / ((q - i : ℕ) : ℚ)) - (-s1 - s2 - s3)) := by
      have hrew : -s1 - s2 - s3 = ∑ i ∈ Finset.Icc 1 M,
          (-((q : ℚ) / (i : ℚ)) - ((q : ℚ) / (i : ℚ)) ^ 2 - ((q : ℚ) / (i : ℚ)) ^ 3) := by
        simp only [s1, s2, s3, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      rw [hrew, ← Finset.sum_sub_distrib]
      exact isPadicZeroMod_sum p 4 _ _ fun i hi => (hqi_approx i hi).1
    have hlin : t1 - t1' = (h1 + h2 / 2) -
        ((∑ i ∈ Finset.Icc 1 M, (q : ℚ) / ((q - i : ℕ) : ℚ)) - (-s1 - s2 - s3)) := by
      simp only [t1', h1, t1] at hsp ⊢; linarith
    rw [hlin]
    exact isPadicZeroMod_sub hh1 hd
  have ht2 : IsPadicZeroMod p 4 (t2 - t2') := by
    have hsp := htail_split (fun j => ((q : ℚ) / (j : ℚ)) ^ 2)
    have hd : IsPadicZeroMod p 4
        ((∑ i ∈ Finset.Icc 1 M, ((q : ℚ) / ((q - i : ℕ) : ℚ)) ^ 2) - (s2 + 2 * s3)) := by
      have hrew : s2 + 2 * s3 = ∑ i ∈ Finset.Icc 1 M,
          (((q : ℚ) / (i : ℚ)) ^ 2 + 2 * ((q : ℚ) / (i : ℚ)) ^ 3) := by
        simp only [s2, s3, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrew, ← Finset.sum_sub_distrib]
      exact isPadicZeroMod_sum p 4 _ _ fun i hi => (hqi_approx i hi).2.1
    have hlin : t2 - t2' =
        -((∑ i ∈ Finset.Icc 1 M, ((q : ℚ) / ((q - i : ℕ) : ℚ)) ^ 2) - (s2 + 2 * s3)) := by
      simp only [t2', h2, t2] at hsp ⊢; linarith
    rw [hlin]
    exact isPadicZeroMod_neg hd
  have ht3 : IsPadicZeroMod p 4 (t3 - s3) := by
    have hsp := htail_split (fun j => ((q : ℚ) / (j : ℚ)) ^ 3)
    have hd : IsPadicZeroMod p 4
        ((∑ i ∈ Finset.Icc 1 M, ((q : ℚ) / ((q - i : ℕ) : ℚ)) ^ 3) - (-s3)) := by
      have hrew : -s3 = ∑ i ∈ Finset.Icc 1 M, (-(((q : ℚ) / (i : ℚ)) ^ 3)) := by
        simp only [s3, Finset.sum_neg_distrib]
      rw [hrew, ← Finset.sum_sub_distrib]
      exact isPadicZeroMod_sum p 4 _ _ fun i hi => (hqi_approx i hi).2.2
    have hlin : t3 - s3 = h3 -
        ((∑ i ∈ Finset.Icc 1 M, ((q : ℚ) / ((q - i : ℕ) : ℚ)) ^ 3) - (-s3)) := by
      simp only [h3, t3] at hsp ⊢; linarith
    rw [hlin]
    exact isPadicZeroMod_sub hh3 hd
  -- Apply `prod_one_add_mod_p4` to the five binomial factors.
  let E : ℚ → ℚ → ℚ → ℚ := fun u1 u2 u3 =>
    1 + u1 + (u1 ^ 2 - u2) / 2 + (u1 ^ 3 - 3 * u1 * u2 + 2 * u3) / 6
  have hinv6 : IsPadicZeroMod p 0 ((6 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 6 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).2.2
  have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
  have hE_int : ∀ {u1 u2 u3 : ℚ}, IsPadicZeroMod p 1 u1 → IsPadicZeroMod p 2 u2 →
      IsPadicZeroMod p 3 u3 → IsPadicZeroMod p 1 (E u1 u2 u3 - 1) := by
    intro u1 u2 u3 hu1 hu2 hu3
    have hrew : E u1 u2 u3 - 1 = (6 : ℚ)⁻¹ *
        (6 * u1 + 3 * u1 ^ 2 - 3 * u2 + u1 ^ 3 - 3 * u1 * u2 + 2 * u3) := by
      simp only [E]; ring
    rw [hrew]
    have m1 : ∀ {z : ℚ} {e : ℕ}, 1 ≤ e → IsPadicZeroMod p e z → IsPadicZeroMod p 1 z :=
      fun hle hz => isPadicZeroMod_mono hle hz
    have m1_mul : ∀ {c z : ℚ}, IsPadicZeroMod p 0 c → IsPadicZeroMod p 1 z →
        IsPadicZeroMod p 1 (c * z) :=
      fun hc hz => by simpa only [zero_add] using isPadicZeroMod_mul hc hz
    have ha := m1_mul (isPadicZeroMod_ofNat p 6) hu1
    have hu1_2 : IsPadicZeroMod p 2 (u1 ^ 2) := by rw [sq]; exact isPadicZeroMod_mul hu1 hu1
    have hu1_3 : IsPadicZeroMod p 3 (u1 ^ 3) := by
      simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hu1
    have hb := m1_mul (isPadicZeroMod_ofNat p 3) (m1 (by omega) hu1_2)
    have hc := m1_mul (isPadicZeroMod_ofNat p 3) (m1 (by omega) hu2)
    have hd := m1 (by omega) hu1_3
    have he : IsPadicZeroMod p 1 (3 * u1 * u2) := by
      rw [mul_assoc]
      exact m1_mul (isPadicZeroMod_ofNat p 3) (m1 (by omega) (isPadicZeroMod_mul hu1 hu2))
    have hf := m1_mul (isPadicZeroMod_ofNat p 2) (m1 (by omega) hu3)
    have htot := isPadicZeroMod_add (isPadicZeroMod_sub (isPadicZeroMod_add
      (isPadicZeroMod_sub (isPadicZeroMod_add ha hb) hc) hd) he) hf
    simpa only [zero_add] using isPadicZeroMod_mul hinv6 htot
  have hE_congr : ∀ {u1 u2 u3 v1 v2 v3 : ℚ},
      IsPadicZeroMod p 0 u1 → IsPadicZeroMod p 0 v1 →
      IsPadicZeroMod p 0 u2 → IsPadicZeroMod p 0 v2 →
      IsPadicZeroMod p 4 (u1 - v1) → IsPadicZeroMod p 4 (u2 - v2) →
      IsPadicZeroMod p 4 (u3 - v3) →
      IsPadicZeroMod p 4 (E u1 u2 u3 - E v1 v2 v3) := by
    intro u1 u2 u3 v1 v2 v3 hu1 hv1 hu2 hv2 d1 d2 d3
    have hrew : E u1 u2 u3 - E v1 v2 v3 = (6 : ℚ)⁻¹ *
        ((u1 - v1) * (6 + 3 * (u1 + v1) + (u1 ^ 2 + u1 * v1 + v1 ^ 2) - 3 * u2) +
          (u2 - v2) * (-3 - 3 * v1) + (u3 - v3) * 2) := by
      simp only [E]; ring
    rw [hrew]
    have z0 : ∀ c : ℤ, IsPadicZeroMod p 0 (c : ℚ) := isPadicZeroMod_of_int p
    have c1 : IsPadicZeroMod p 0
        (6 + 3 * (u1 + v1) + (u1 ^ 2 + u1 * v1 + v1 ^ 2) - 3 * u2) := by
      have p1 := isPadicZeroMod_add (z0 6) (isPadicZeroMod_mul (z0 3) (isPadicZeroMod_add hu1 hv1))
      have hu1_sq : IsPadicZeroMod p 0 (u1 ^ 2) := by rw [sq]; exact isPadicZeroMod_mul hu1 hu1
      have hv1_sq : IsPadicZeroMod p 0 (v1 ^ 2) := by rw [sq]; exact isPadicZeroMod_mul hv1 hv1
      have p2 := isPadicZeroMod_add (isPadicZeroMod_add hu1_sq (isPadicZeroMod_mul hu1 hv1)) hv1_sq
      have p3 := isPadicZeroMod_mul (z0 3) hu2
      exact isPadicZeroMod_sub (isPadicZeroMod_add p1 p2) p3
    have c2 : IsPadicZeroMod p 0 (-3 - 3 * v1) :=
      isPadicZeroMod_sub (z0 (-3)) (isPadicZeroMod_mul (z0 3) hv1)
    have tA : IsPadicZeroMod p 4
        ((u1 - v1) * (6 + 3 * (u1 + v1) + (u1 ^ 2 + u1 * v1 + v1 ^ 2) - 3 * u2)) := by
      simpa only [add_zero] using isPadicZeroMod_mul d1 c1
    have tB : IsPadicZeroMod p 4 ((u2 - v2) * (-3 - 3 * v1)) := by
      simpa only [add_zero] using isPadicZeroMod_mul d2 c2
    have tC : IsPadicZeroMod p 4 ((u3 - v3) * 2) := by
      simpa only [add_zero] using isPadicZeroMod_mul d3 (isPadicZeroMod_ofNat p 2)
    simpa only [zero_add] using
      isPadicZeroMod_mul hinv6 (isPadicZeroMod_add (isPadicZeroMod_add tA tB) tC)
  -- Five binomial approximations modulo `p^4`:
  have hB_qm1 : IsPadicZeroMod p 4 ((Nat.choose (q - 1) M : ℚ) - E (-s1) s2 (-s3)) := by
    rw [choose_sub_one_eq_prod q M (by omega), hM_even.neg_one_pow, one_mul]
    have hpr := prod_one_add_mod_p4 hp hp5 M (fun j => -((q : ℚ) / (j : ℚ))) fun j hj =>
      isPadicZeroMod_neg (hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩))
    have he1 : (∑ j ∈ Finset.Icc 1 M, -((q : ℚ) / (j : ℚ))) = -s1 := Finset.sum_neg_distrib _
    have he2 : (∑ j ∈ Finset.Icc 1 M, (-((q : ℚ) / (j : ℚ))) ^ 2) = s2 :=
      Finset.sum_congr rfl fun _ _ => neg_sq _
    have he3 : (∑ j ∈ Finset.Icc 1 M, (-((q : ℚ) / (j : ℚ))) ^ 3) = -s3 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hpe : (∏ j ∈ Finset.Icc 1 M, (1 - (q : ℚ) / (j : ℚ))) =
        ∏ j ∈ Finset.Icc 1 M, (1 + -((q : ℚ) / (j : ℚ))) :=
      Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _
    rw [hpe]
    simpa only [he1, he2, he3, E] using hpr
  have hB_qM : IsPadicZeroMod p 4 ((Nat.choose (q + M) M : ℚ) - E s1 s2 s3) := by
    rw [choose_add_eq_prod q M]
    exact prod_one_add_mod_p4 hp hp5 M (fun j => (q : ℚ) / (j : ℚ)) fun j hj =>
      hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  have ht1_0 : IsPadicZeroMod p 0 t1 := isPadicZeroMod_mono (by omega)
    (isPadicZeroMod_sum p 1 _ _ fun j hj =>
      hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩))
  have ht2_0 : IsPadicZeroMod p 0 t2 := isPadicZeroMod_sum p 0 _ _ fun j hj => by
    have h1j := isPadicZeroMod_mono (Nat.zero_le 1) (hterm j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩))
    exact (by rw [sq]; exact isPadicZeroMod_mul h1j h1j)
  have hh2_half3 : IsPadicZeroMod p 3 (h2 / 2) := by
    rw [div_eq_inv_mul]; simpa only [zero_add] using isPadicZeroMod_mul hinv2 hh2
  have ht1'_1 : IsPadicZeroMod p 1 t1' :=
    isPadicZeroMod_sub
      (isPadicZeroMod_add (isPadicZeroMod_add hs1 (isPadicZeroMod_mono (by omega) hs2))
        (isPadicZeroMod_mono (by omega) hs3))
      (isPadicZeroMod_mono (by omega) hh2_half3)
  have h2s3_2 : IsPadicZeroMod p 2 (2 * s3) := by
    simpa only [zero_add] using
      isPadicZeroMod_mul (isPadicZeroMod_ofNat p 2) (isPadicZeroMod_mono (by omega) hs3)
  have ht2'_2 : IsPadicZeroMod p 2 t2' :=
    isPadicZeroMod_sub (isPadicZeroMod_sub (isPadicZeroMod_mono (by omega) hh2) hs2) h2s3_2
  have hB_q2M : IsPadicZeroMod p 4 ((Nat.choose (q + 2 * M) (2 * M) : ℚ) - E t1' t2' s3) := by
    rw [choose_add_eq_prod q (2 * M)]
    have hpr := prod_one_add_mod_p4 hp hp5 (2 * M) (fun j => (q : ℚ) / (j : ℚ)) fun j hj =>
      hterm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
    have hcg := hE_congr ht1_0 (isPadicZeroMod_mono (by omega) ht1'_1)
      ht2_0 (isPadicZeroMod_mono (by omega) ht2'_2) ht1 ht2 ht3
    convert isPadicZeroMod_add hpr hcg using 1; simp only [E, t1, t2, t3]; ring
  have hB_2q2M : IsPadicZeroMod p 4
      ((Nat.choose (2 * q + 2 * M) (2 * M) : ℚ) - E (2 * t1') (4 * t2') (8 * s3)) := by
    rw [choose_add_eq_prod (2 * q) (2 * M)]
    have hpr := prod_one_add_mod_p4 hp hp5 (2 * M) (fun j => ((2 * q : ℕ) : ℚ) / (j : ℚ))
      fun j hj => by
        have h1j := hterm j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
        have hrew : ((2 * q : ℕ) : ℚ) / (j : ℚ) = 2 * ((q : ℚ) / (j : ℚ)) := by push_cast; ring
        rw [hrew]
        simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 2) h1j
    have he1 : (∑ j ∈ Finset.Icc 1 (2 * M), ((2 * q : ℕ) : ℚ) / (j : ℚ)) = 2 * t1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    have he2 : (∑ j ∈ Finset.Icc 1 (2 * M), (((2 * q : ℕ) : ℚ) / (j : ℚ)) ^ 2) = 4 * t2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    have he3 : (∑ j ∈ Finset.Icc 1 (2 * M), (((2 * q : ℕ) : ℚ) / (j : ℚ)) ^ 3) = 8 * t3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    simp only [he1, he2, he3] at hpr
    have mc : ∀ {c z : ℚ} {e : ℕ}, IsPadicZeroMod p 0 c → IsPadicZeroMod p e z →
        IsPadicZeroMod p e (c * z) :=
      fun hc hz => by simpa only [zero_add] using isPadicZeroMod_mul hc hz
    have c2p := isPadicZeroMod_ofNat p 2
    have c4p := isPadicZeroMod_ofNat p 4
    have c8p := isPadicZeroMod_ofNat p 8
    have hcg := hE_congr (mc c2p ht1_0) (mc c2p (isPadicZeroMod_mono (Nat.zero_le 1) ht1'_1))
      (mc c4p ht2_0) (mc c4p (isPadicZeroMod_mono (Nat.zero_le 2) ht2'_2))
      (by simpa only [mul_sub] using mc c2p ht1)
      (by simpa only [mul_sub] using mc c4p ht2)
      (by simpa only [mul_sub] using mc c8p ht3)
    convert isPadicZeroMod_add hpr hcg using 1; simp only [E, t1, t2, t3]; ring
  have hB_2q : IsPadicZeroMod p 4 ((Nat.choose (2 * q) q : ℚ) / 2 - (1 - h2)) := by
    have hhalf : (Nat.choose (2 * q) q : ℚ) / 2 = (Nat.choose (q + (q - 1)) (q - 1) : ℚ) := by
      have hc := choose_two_mul_eq_two_mul q (by omega)
      have ha : 2 * q - 1 = q + (q - 1) := by omega
      rw [ha] at hc
      have hcq : (Nat.choose (2 * q) q : ℚ) = 2 * (Nat.choose (q + (q - 1)) (q - 1) : ℚ) := by
        exact_mod_cast hc
      linarith
    rw [hhalf, choose_add_eq_prod q (q - 1)]
    have hpr := prod_one_add_mod_p4 hp hp5 (q - 1) (fun j => (q : ℚ) / (j : ℚ)) hterm
    have hdiff : IsPadicZeroMod p 4 (E h1 h2 h3 - (1 - h2)) := by
      have hrew : E h1 h2 h3 - (1 - h2) = (h1 + h2 / 2) +
          (6 : ℚ)⁻¹ * (3 * h1 ^ 2 + h1 ^ 3 - 3 * h1 * h2 + 2 * h3) := by
        simp only [E]; ring
      rw [hrew]
      refine isPadicZeroMod_add hh1 ?_
      have p1 : IsPadicZeroMod p 4 (3 * h1 ^ 2) := by
        have hsq : IsPadicZeroMod p 6 (h1 ^ 2) := by rw [sq]; exact isPadicZeroMod_mul hh1_3 hh1_3
        exact isPadicZeroMod_mono (by omega : 4 ≤ 6)
          (by simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) hsq)
      have p2 : IsPadicZeroMod p 4 (h1 ^ 3) := isPadicZeroMod_mono (by omega : 4 ≤ 9)
        (by simpa only [show 3 * 3 = 9 from rfl] using isPadicZeroMod_pow 3 hh1_3)
      have p3 : IsPadicZeroMod p 4 (3 * h1 * h2) := isPadicZeroMod_mono (by omega : 4 ≤ 6)
        (by rw [mul_assoc]; simpa only [zero_add] using
          isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) (isPadicZeroMod_mul hh1_3 hh2))
      have p4 : IsPadicZeroMod p 4 (2 * h3) := by
        simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 2) hh3
      simpa only [zero_add] using isPadicZeroMod_mul hinv6
        (isPadicZeroMod_add (isPadicZeroMod_sub (isPadicZeroMod_add p1 p2) p3) p4)
    have hcomb := isPadicZeroMod_add hpr hdiff
    have hrew : ((∏ i ∈ Finset.Icc 1 (q - 1), (1 + (q : ℚ) / (i : ℚ))) - E h1 h2 h3) +
        (E h1 h2 h3 - (1 - h2)) =
        (∏ j ∈ Finset.Icc 1 (q - 1), (1 + (q : ℚ) / (j : ℚ))) - (1 - h2) := by ring
    dsimp only [E, h1, h2, h3] at hrew
    rwa [hrew] at hcomb
  -- Clear `binom(q + M, M)` (a `p`-adic unit) and verify the polynomial cancellation modulo `p^4`.
  unfold closedFactor
  dsimp only
  rw [hM_even.neg_one_pow, sub_self, mul_zero, zero_mul, add_zero]
  set A1 : ℚ := (Nat.choose (q - 1) M : ℚ)
  set A2 : ℚ := (Nat.choose (q + M) M : ℚ)
  set A3 : ℚ := (Nat.choose (q + 2 * M) (2 * M) : ℚ)
  set A4 : ℚ := (Nat.choose (2 * q + 2 * M) (2 * M) : ℚ)
  set A5 : ℚ := (Nat.choose (2 * q) q : ℚ) / 2
  have hA2_nz : A2 ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hA2_inv : IsPadicZeroMod p 0 A2⁻¹ := by
    have hA2_1 : IsPadicZeroMod p 1 (A2 - 1) := by
      have h1 := isPadicZeroMod_mono (by omega : 1 ≤ 4) hB_qM
      have h2 := hE_int hs1 hs2 hs3
      simpa only [sub_add_sub_cancel] using isPadicZeroMod_add h1 h2
    have hrw : A2 = 1 + (A2 - 1) := by ring
    rw [hrw]
    exact isPadicZeroMod_inv_one_add p hp hA2_1
  have hrewW : A1 * (4 * A3 - A5 * A4 / A2) - 3 =
      A2⁻¹ * (A1 * (4 * A3 * A2 - A5 * A4) - 3 * A2) := by
    field_simp
  rw [hrewW]
  suffices hmain : IsPadicZeroMod p 4 (A1 * (4 * A3 * A2 - A5 * A4) - 3 * A2) by
    simpa only [zero_add] using isPadicZeroMod_mul hA2_inv hmain
  -- Replace `A1, A2, A3, A4, A5` by `E1, E2, E3, E4, E5` modulo `p^4`.
  set E1 : ℚ := E (-s1) s2 (-s3)
  set E2 : ℚ := E s1 s2 s3
  set E3 : ℚ := E t1' t2' s3
  set E4 : ℚ := E (2 * t1') (4 * t2') (8 * s3)
  set E5 : ℚ := 1 - h2
  have int_of_nat : ∀ n : ℕ, IsPadicZeroMod p 0 (n : ℚ) := fun n => isPadicZeroMod_nat p n
  have hA1_0 : IsPadicZeroMod p 0 A1 := int_of_nat _
  have hA2_0 : IsPadicZeroMod p 0 A2 := int_of_nat _
  have hA3_0 : IsPadicZeroMod p 0 A3 := int_of_nat _
  have hA4_0 : IsPadicZeroMod p 0 A4 := int_of_nat _
  have hA5_0 : IsPadicZeroMod p 0 A5 := by
    rw [show A5 = (2 : ℚ)⁻¹ * (Nat.choose (2 * q) q : ℚ) by simp only [A5]; ring]
    simpa only [zero_add] using isPadicZeroMod_mul hinv2 (int_of_nat _)
  have e0 : ∀ {a e : ℚ}, IsPadicZeroMod p 0 a → IsPadicZeroMod p 4 (a - e) →
      IsPadicZeroMod p 0 e := fun ha hd => by
    simpa only [sub_sub_cancel] using isPadicZeroMod_sub ha (isPadicZeroMod_mono (by omega) hd)
  have hE1_0 := e0 hA1_0 hB_qm1
  have hE2_0 := e0 hA2_0 hB_qM
  have hE3_0 := e0 hA3_0 hB_q2M
  have hE4_0 := e0 hA4_0 hB_2q2M
  have hE5_0 := e0 hA5_0 hB_2q
  have mul_congr : ∀ {a1 b1 a2 b2 : ℚ},
      IsPadicZeroMod p 0 a1 → IsPadicZeroMod p 0 b2 →
      IsPadicZeroMod p 4 (a1 - b1) → IsPadicZeroMod p 4 (a2 - b2) →
      IsPadicZeroMod p 4 (a1 * a2 - b1 * b2) := by
    intro a1 b1 a2 b2 ha1 hb2 d1 d2
    have hr : a1 * a2 - b1 * b2 = a1 * (a2 - b2) + (a1 - b1) * b2 := by ring
    rw [hr]
    refine isPadicZeroMod_add ?_ ?_
    · simpa only [zero_add] using isPadicZeroMod_mul ha1 d2
    · simpa only [add_zero] using isPadicZeroMod_mul d1 hb2
  have mc4 : ∀ (c : ℤ) {z : ℚ}, IsPadicZeroMod p 4 z → IsPadicZeroMod p 4 ((c : ℚ) * z) :=
    fun c {_} hz => by simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_of_int p c) hz
  have mc0 : ∀ (c : ℤ) {z : ℚ}, IsPadicZeroMod p 0 z → IsPadicZeroMod p 0 ((c : ℚ) * z) :=
    fun c {_} hz => by simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_of_int p c) hz
  have hd32 : IsPadicZeroMod p 4 (4 * A3 * A2 - 4 * E3 * E2) := by
    simpa only [mul_assoc, ← mul_sub, Int.cast_ofNat] using
      mc4 4 (mul_congr hA3_0 hE2_0 hB_q2M hB_qM)
  have hd54 : IsPadicZeroMod p 4 (A5 * A4 - E5 * E4) := mul_congr hA5_0 hE4_0 hB_2q hB_2q2M
  have hdbr : IsPadicZeroMod p 4 ((4 * A3 * A2 - A5 * A4) - (4 * E3 * E2 - E5 * E4)) := by
    have hr : (4 * A3 * A2 - A5 * A4) - (4 * E3 * E2 - E5 * E4) =
        (4 * A3 * A2 - 4 * E3 * E2) - (A5 * A4 - E5 * E4) := by ring
    rw [hr]; exact isPadicZeroMod_sub hd32 hd54
  have hbrE0 : IsPadicZeroMod p 0 (4 * E3 * E2 - E5 * E4) :=
    isPadicZeroMod_sub (by rw [mul_assoc]; exact mc0 4 (isPadicZeroMod_mul hE3_0 hE2_0))
      (isPadicZeroMod_mul hE5_0 hE4_0)
  have hdprod := mul_congr hA1_0 hbrE0 hB_qm1 hdbr
  have hdsub : IsPadicZeroMod p 4
      ((A1 * (4 * A3 * A2 - A5 * A4) - 3 * A2) - (E1 * (4 * E3 * E2 - E5 * E4) - 3 * E2)) := by
    have hr : (A1 * (4 * A3 * A2 - A5 * A4) - 3 * A2) - (E1 * (4 * E3 * E2 - E5 * E4) - 3 * E2) =
        (A1 * (4 * A3 * A2 - A5 * A4) - E1 * (4 * E3 * E2 - E5 * E4)) - 3 * (A2 - E2) := by ring
    rw [hr]
    exact isPadicZeroMod_sub hdprod (by simpa only [Int.cast_ofNat] using mc4 3 hB_qM)
  -- Finally, `E1 * (4 * E3 * E2 - E5 * E4) - 3 * E2` has EVERY term of weighted degree `≥ 4`.
  suffices hpoly : IsPadicZeroMod p 4 (E1 * (4 * E3 * E2 - E5 * E4) - 3 * E2) by
    simpa only [sub_add_cancel] using isPadicZeroMod_add hdsub hpoly
  -- Rescale `s1 = p * a1`, `s2 = p^2 * a2`, `s3 = p^3 * a3`, `h2 = p^3 * b3` in the local subring.
  set a1 : ℚ := s1 / (p : ℚ)
  set a2 : ℚ := s2 / (p : ℚ) ^ 2
  set a3 : ℚ := s3 / (p : ℚ) ^ 3
  set b3 : ℚ := h2 / (p : ℚ) ^ 3
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have div_pow_int : ∀ (k : ℕ) {z : ℚ}, IsPadicZeroMod p k z →
      IsPadicZeroMod p 0 (z / (p : ℚ) ^ k) := by
    intro k z hz
    rw [isPadicZeroMod_iff] at hz ⊢
    rcases hz with ⟨u, v, hv, hcop, rfl⟩
    refine ⟨u, v, hv, hcop, ?_⟩
    simp only [pow_zero, one_mul]
    push_cast
    field_simp
  have ha1 : IsPadicZeroMod p 0 a1 := by
    simpa only [a1, pow_one] using div_pow_int 1 (by simpa only [pow_one] using hs1)
  have ha2 : IsPadicZeroMod p 0 a2 := div_pow_int 2 hs2
  have ha3 : IsPadicZeroMod p 0 a3 := div_pow_int 3 hs3
  have hb3 : IsPadicZeroMod p 0 b3 := div_pow_int 3 hh2
  have hs1_eq : s1 = (p : ℚ) * a1 := by simp only [a1]; field_simp
  have hs2_eq : s2 = (p : ℚ) ^ 2 * a2 := by simp only [a2]; field_simp
  have hs3_eq : s3 = (p : ℚ) ^ 3 * a3 := by simp only [a3]; field_simp
  have hh2_eq : h2 = (p : ℚ) ^ 3 * b3 := by simp only [b3]; field_simp
  set P0 : ℚ := (p : ℚ)
  let R0 : Subring ℚ :=
    { carrier := {x : ℚ | IsPadicZeroMod p 0 x}
      mul_mem' := fun {x y} hx hy =>
        show IsPadicZeroMod p 0 (x * y) by simpa only [zero_add] using isPadicZeroMod_mul hx hy
      one_mem' := isPadicZeroMod_one p
      add_mem' := fun hx hy => isPadicZeroMod_add hx hy
      zero_mem' := isPadicZeroMod_zero p 0
      neg_mem' := fun hx => isPadicZeroMod_neg hx }
  have mP : P0 ∈ R0 := isPadicZeroMod_of_int p (p : ℤ)
  have m2 : (2⁻¹ : ℚ) ∈ R0 := hinv2
  have m6 : (6⁻¹ : ℚ) ∈ R0 := hinv6
  have ma1 : a1 ∈ R0 := ha1
  have ma2 : a2 ∈ R0 := ha2
  have ma3 : a3 ∈ R0 := ha3
  have mb3 : b3 ∈ R0 := hb3
  let T1 : ℚ := 1 - P0 * a1 + P0 ^ 2 * ((a1 ^ 2 - a2) * 2⁻¹) +
    P0 ^ 3 * ((-a1 ^ 3 + 3 * a1 * a2 - 2 * a3) * 6⁻¹)
  let T2 : ℚ := 1 + P0 * a1 + P0 ^ 2 * ((a1 ^ 2 - a2) * 2⁻¹) +
    P0 ^ 3 * ((a1 ^ 3 - 3 * a1 * a2 + 2 * a3) * 6⁻¹)
  let T3 : ℚ := 1 + P0 * a1 + P0 ^ 2 * ((a1 ^ 2 + 3 * a2) * 2⁻¹) +
    P0 ^ 3 * ((a1 ^ 3 + 9 * a1 * a2 + 14 * a3 - 6 * b3) * 6⁻¹)
  let T4 : ℚ := 1 + P0 * (2 * a1) + P0 ^ 2 * (2 * a1 ^ 2 + 4 * a2) +
    P0 ^ 3 * ((8 * a1 ^ 3 + 48 * a1 * a2 + 52 * a3 - 18 * b3) * 6⁻¹)
  have hE1_eq : E1 = T1 := by
    simp only [E1, T1, E, hs1_eq, hs2_eq, hs3_eq, P0]; ring
  have hE2_eq : E2 = T2 := by
    simp only [E2, T2, E, hs1_eq, hs2_eq, hs3_eq, P0]; ring
  have mod4_of_mem : ∀ {z : ℚ}, (∃ u ∈ R0, z = P0 ^ 4 * u) → IsPadicZeroMod p 4 z := by
    rintro z ⟨u, hu, rfl⟩
    have hp4 : IsPadicZeroMod p 4 (P0 ^ 4) := by
      simpa only [P0, Int.cast_pow, Int.cast_natCast] using
        isPadicZeroMod_intCast p 4 ((p : ℤ) ^ 4) (dvd_refl _)
    simpa only [add_zero] using isPadicZeroMod_mul hp4 hu
  have hE3_T3 : IsPadicZeroMod p 4 (E3 - T3) := by
    refine mod4_of_mem ?_
    set d : ℚ := a3 - 2⁻¹ * b3
    have md : d ∈ R0 := R0.sub_mem ma3 (R0.mul_mem m2 mb3)
    set c : ℚ := b3 - 2 * a3
    have mc : c ∈ R0 := R0.sub_mem mb3 (R0.mul_mem (isPadicZeroMod_ofNat p 2) ma3)
    refine ⟨2⁻¹ * (a2 ^ 2 + 2 * a1 * d + P0 * 2 * a2 * d + P0 ^ 2 * d ^ 2) +
      6⁻¹ * (3 * a1 ^ 2 * a2 + 3 * a1 * a2 ^ 2 * P0 + a2 ^ 3 * P0 ^ 2 +
        3 * (a1 + P0 * a2) ^ 2 * d * P0 + 3 * (a1 + P0 * a2) * d ^ 2 * P0 ^ 3 +
        d ^ 3 * P0 ^ 5 - 3 * a1 * c - 3 * a2 * (-a2 + P0 * c) -
        3 * d * P0 * (-a2 + P0 * c)), ?_, ?_⟩
    · have m3 : (3 : ℚ) ∈ R0 := isPadicZeroMod_ofNat p 3
      have mn2 : (2 : ℚ) ∈ R0 := isPadicZeroMod_ofNat p 2
      have msum : a1 + P0 * a2 ∈ R0 := R0.add_mem ma1 (R0.mul_mem mP ma2)
      have mnc : -a2 + P0 * c ∈ R0 := R0.add_mem (R0.neg_mem ma2) (R0.mul_mem mP mc)
      have mp1 : a2 ^ 2 + 2 * a1 * d + P0 * 2 * a2 * d + P0 ^ 2 * d ^ 2 ∈ R0 :=
        R0.add_mem (R0.add_mem (R0.add_mem (R0.pow_mem ma2 2)
          (R0.mul_mem (R0.mul_mem mn2 ma1) md))
          (R0.mul_mem (R0.mul_mem (R0.mul_mem mP mn2) ma2) md))
          (R0.mul_mem (R0.pow_mem mP 2) (R0.pow_mem md 2))
      have mp2 : 3 * a1 ^ 2 * a2 + 3 * a1 * a2 ^ 2 * P0 + a2 ^ 3 * P0 ^ 2 +
          3 * (a1 + P0 * a2) ^ 2 * d * P0 + 3 * (a1 + P0 * a2) * d ^ 2 * P0 ^ 3 +
          d ^ 3 * P0 ^ 5 - 3 * a1 * c - 3 * a2 * (-a2 + P0 * c) -
          3 * d * P0 * (-a2 + P0 * c) ∈ R0 :=
        R0.sub_mem (R0.sub_mem (R0.sub_mem (R0.add_mem (R0.add_mem (R0.add_mem
          (R0.add_mem (R0.add_mem
            (R0.mul_mem (R0.mul_mem m3 (R0.pow_mem ma1 2)) ma2)
            (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 ma1) (R0.pow_mem ma2 2)) mP))
            (R0.mul_mem (R0.pow_mem ma2 3) (R0.pow_mem mP 2)))
            (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 (R0.pow_mem msum 2)) md) mP))
            (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 msum) (R0.pow_mem md 2)) (R0.pow_mem mP 3)))
            (R0.mul_mem (R0.pow_mem md 3) (R0.pow_mem mP 5)))
            (R0.mul_mem (R0.mul_mem m3 ma1) mc))
            (R0.mul_mem (R0.mul_mem m3 ma2) mnc))
            (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 md) mP) mnc)
      exact R0.add_mem (R0.mul_mem m2 mp1) (R0.mul_mem m6 mp2)
    · simp only [E3, T3, E, t1', t2', hs1_eq, hs2_eq, hs3_eq, hh2_eq, P0, d, c]; ring
  have hE4_T4 : IsPadicZeroMod p 4 (E4 - T4) := by
    refine mod4_of_mem ?_
    set d : ℚ := a3 - 2⁻¹ * b3
    have md : d ∈ R0 := R0.sub_mem ma3 (R0.mul_mem m2 mb3)
    set c : ℚ := b3 - 2 * a3
    have mc : c ∈ R0 := R0.sub_mem mb3 (R0.mul_mem (isPadicZeroMod_ofNat p 2) ma3)
    refine ⟨2 * (a2 ^ 2 + 2 * a1 * d + P0 * 2 * a2 * d + P0 ^ 2 * d ^ 2) +
      6⁻¹ * (8 * (3 * a1 ^ 2 * a2 + 3 * a1 * a2 ^ 2 * P0 + a2 ^ 3 * P0 ^ 2 +
        3 * (a1 + P0 * a2) ^ 2 * d * P0 + 3 * (a1 + P0 * a2) * d ^ 2 * P0 ^ 3 +
        d ^ 3 * P0 ^ 5) - 24 * (a1 * c + a2 * (-a2 + P0 * c) +
        d * P0 * (-a2 + P0 * c))), ?_, ?_⟩
    · have m3 : (3 : ℚ) ∈ R0 := isPadicZeroMod_ofNat p 3
      have mn2 : (2 : ℚ) ∈ R0 := isPadicZeroMod_ofNat p 2
      have msum : a1 + P0 * a2 ∈ R0 := R0.add_mem ma1 (R0.mul_mem mP ma2)
      have mnc : -a2 + P0 * c ∈ R0 := R0.add_mem (R0.neg_mem ma2) (R0.mul_mem mP mc)
      have mp1 : a2 ^ 2 + 2 * a1 * d + P0 * 2 * a2 * d + P0 ^ 2 * d ^ 2 ∈ R0 :=
        R0.add_mem (R0.add_mem (R0.add_mem (R0.pow_mem ma2 2)
          (R0.mul_mem (R0.mul_mem mn2 ma1) md))
          (R0.mul_mem (R0.mul_mem (R0.mul_mem mP mn2) ma2) md))
          (R0.mul_mem (R0.pow_mem mP 2) (R0.pow_mem md 2))
      have mq1 : 3 * a1 ^ 2 * a2 + 3 * a1 * a2 ^ 2 * P0 + a2 ^ 3 * P0 ^ 2 +
          3 * (a1 + P0 * a2) ^ 2 * d * P0 + 3 * (a1 + P0 * a2) * d ^ 2 * P0 ^ 3 +
          d ^ 3 * P0 ^ 5 ∈ R0 :=
        R0.add_mem (R0.add_mem (R0.add_mem (R0.add_mem (R0.add_mem
          (R0.mul_mem (R0.mul_mem m3 (R0.pow_mem ma1 2)) ma2)
          (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 ma1) (R0.pow_mem ma2 2)) mP))
          (R0.mul_mem (R0.pow_mem ma2 3) (R0.pow_mem mP 2)))
          (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 (R0.pow_mem msum 2)) md) mP))
          (R0.mul_mem (R0.mul_mem (R0.mul_mem m3 msum) (R0.pow_mem md 2)) (R0.pow_mem mP 3)))
          (R0.mul_mem (R0.pow_mem md 3) (R0.pow_mem mP 5))
      have mq2 : a1 * c + a2 * (-a2 + P0 * c) + d * P0 * (-a2 + P0 * c) ∈ R0 :=
        R0.add_mem (R0.add_mem (R0.mul_mem ma1 mc) (R0.mul_mem ma2 mnc))
          (R0.mul_mem (R0.mul_mem md mP) mnc)
      exact R0.add_mem (R0.mul_mem mn2 mp1) (R0.mul_mem m6
        (R0.sub_mem (R0.mul_mem (isPadicZeroMod_ofNat p 8) mq1)
          (R0.mul_mem (isPadicZeroMod_ofNat p 24) mq2)))
    · simp only [E4, T4, E, t1', t2', hs1_eq, hs2_eq, hs3_eq, hh2_eq, P0, d, c]; ring
  have hT1_0 : T1 ∈ R0 := hE1_eq ▸ hE1_0
  have hT2_0 : T2 ∈ R0 := hE2_eq ▸ hE2_0
  have hrep : IsPadicZeroMod p 4
      ((E1 * (4 * E3 * E2 - E5 * E4) - 3 * E2) -
        (T1 * (4 * T3 * T2 - E5 * T4) - 3 * T2)) := by
    have h1 : (E1 * (4 * E3 * E2 - E5 * E4) - 3 * E2) -
        (T1 * (4 * T3 * T2 - E5 * T4) - 3 * T2) =
        4 * T1 * T2 * (E3 - T3) - T1 * E5 * (E4 - T4) := by rw [hE1_eq, hE2_eq]; ring
    rw [h1]
    refine isPadicZeroMod_sub ?_ ?_
    · have hc : IsPadicZeroMod p 0 (4 * T1 * T2) :=
        R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 4) hT1_0) hT2_0
      simpa only [zero_add] using isPadicZeroMod_mul hc hE3_T3
    · have hc : IsPadicZeroMod p 0 (T1 * E5) := R0.mul_mem hT1_0 hE5_0
      simpa only [zero_add] using isPadicZeroMod_mul hc hE4_T4
  suffices hT : IsPadicZeroMod p 4 (T1 * (4 * T3 * T2 - E5 * T4) - 3 * T2) by
    simpa only [sub_add_cancel] using isPadicZeroMod_add hrep hT
  set u2 : ℚ := (a1 ^ 2 - a2) * 2⁻¹
  set u3 : ℚ := (a1 ^ 3 - 3 * a1 * a2 + 2 * a3) * 6⁻¹
  set v2 : ℚ := (a1 ^ 2 + 3 * a2) * 2⁻¹
  set v3 : ℚ := (a1 ^ 3 + 9 * a1 * a2 + 14 * a3 - 6 * b3) * 6⁻¹
  set w2 : ℚ := 2 * a1 ^ 2 + 4 * a2
  set w3 : ℚ := (8 * a1 ^ 3 + 48 * a1 * a2 + 52 * a3 - 18 * b3) * 6⁻¹
  have mu2 : u2 ∈ R0 := R0.mul_mem (R0.sub_mem (R0.pow_mem ma1 2) ma2) m2
  have mu3 : u3 ∈ R0 := R0.mul_mem (R0.add_mem
    (R0.sub_mem (R0.pow_mem ma1 3) (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 3) ma1) ma2))
    (R0.mul_mem (isPadicZeroMod_ofNat p 2) ma3)) m6
  have mv2 : v2 ∈ R0 := R0.mul_mem
    (R0.add_mem (R0.pow_mem ma1 2) (R0.mul_mem (isPadicZeroMod_ofNat p 3) ma2)) m2
  have mv3 : v3 ∈ R0 := R0.mul_mem (R0.sub_mem (R0.add_mem
    (R0.add_mem (R0.pow_mem ma1 3) (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 9) ma1) ma2))
    (R0.mul_mem (isPadicZeroMod_ofNat p 14) ma3)) (R0.mul_mem (isPadicZeroMod_ofNat p 6) mb3)) m6
  have mw2 : w2 ∈ R0 := R0.add_mem (R0.mul_mem (isPadicZeroMod_ofNat p 2) (R0.pow_mem ma1 2))
    (R0.mul_mem (isPadicZeroMod_ofNat p 4) ma2)
  have mw3 : w3 ∈ R0 := R0.mul_mem (R0.sub_mem (R0.add_mem
    (R0.add_mem (R0.mul_mem (isPadicZeroMod_ofNat p 8) (R0.pow_mem ma1 3))
      (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 48) ma1) ma2))
    (R0.mul_mem (isPadicZeroMod_ofNat p 52) ma3)) (R0.mul_mem (isPadicZeroMod_ofNat p 18) mb3)) m6
  -- Compute coefficients `k4..k9` of `P0^4..P0^9` in `T1 * (4*T3*T2 - E5*T4) - 3*T2`.
  -- Expand `4 * T3 * T2 - E5 * T4 = d0 + d1*P0 + d2*P0^2 + d3*P0^3 + P0^4 * remD` over `R0`.
  set d0 : ℚ := 3
  set d1 : ℚ := 6 * a1
  set d2 : ℚ := 4 * (u2 + a1 ^ 2 + v2) - w2
  set d3 : ℚ := 4 * (u3 + a1 * u2 + a1 * v2 + v3) - w3 + b3
  set remD : ℚ :=
    4 * ((v2 * u2 + a1 * u3 + v3 * a1) + P0 * (v2 * u3 + v3 * u2) + P0 ^ 2 * (v3 * u3)) +
    b3 * (2 * a1 + P0 * w2 + P0 ^ 2 * w3)
  have mremD : remD ∈ R0 := R0.add_mem
    (R0.mul_mem (isPadicZeroMod_ofNat p 4)
      (R0.add_mem (R0.add_mem
        (R0.add_mem (R0.add_mem (R0.mul_mem mv2 mu2) (R0.mul_mem ma1 mu3)) (R0.mul_mem mv3 ma1))
        (R0.mul_mem mP (R0.add_mem (R0.mul_mem mv2 mu3) (R0.mul_mem mv3 mu2))))
        (R0.mul_mem (R0.pow_mem mP 2) (R0.mul_mem mv3 mu3))))
    (R0.mul_mem mb3 (R0.add_mem (R0.add_mem (R0.mul_mem (isPadicZeroMod_ofNat p 2) ma1)
      (R0.mul_mem mP mw2)) (R0.mul_mem (R0.pow_mem mP 2) mw3)))
  have hD : 4 * T3 * T2 - E5 * T4 =
      d0 + P0 * d1 + P0 ^ 2 * d2 + P0 ^ 3 * d3 + P0 ^ 4 * remD := by
    simp only [T2, T3, T4, E5, hh2_eq, P0, d0, d1, d2, d3, remD, u2, u3, v2, v3, w2, w3]
    ring
  have md2 : d2 ∈ R0 := R0.sub_mem
    (R0.mul_mem (isPadicZeroMod_ofNat p 4)
      (R0.add_mem (R0.add_mem mu2 (R0.pow_mem ma1 2)) mv2)) mw2
  have md1 : d1 ∈ R0 := R0.mul_mem (isPadicZeroMod_ofNat p 6) ma1
  have md3 : d3 ∈ R0 := R0.add_mem (R0.sub_mem
    (R0.mul_mem (isPadicZeroMod_ofNat p 4)
      (R0.add_mem (R0.add_mem (R0.add_mem mu3 (R0.mul_mem ma1 mu2)) (R0.mul_mem ma1 mv2)) mv3))
    mw3) mb3
  set remTot : ℚ := (-a1 * d3 + u2 * d2 - u3 * d1) + P0 * (u2 * d3 - u3 * d2) +
    P0 ^ 2 * (-u3 * d3) + T1 * remD
  have mremTot : remTot ∈ R0 := R0.add_mem (R0.add_mem (R0.add_mem
    (R0.sub_mem (R0.add_mem (R0.mul_mem (R0.neg_mem ma1) md3) (R0.mul_mem mu2 md2))
      (R0.mul_mem mu3 md1))
    (R0.mul_mem mP (R0.sub_mem (R0.mul_mem mu2 md3) (R0.mul_mem mu3 md2))))
    (R0.mul_mem (R0.pow_mem mP 2) (R0.mul_mem (R0.neg_mem mu3) md3)))
    (R0.mul_mem hT1_0 mremD)
  refine mod4_of_mem ⟨remTot, mremTot, ?_⟩
  have hT1u : T1 = 1 - P0 * a1 + P0 ^ 2 * u2 - P0 ^ 3 * u3 := by
    simp only [T1, u2, u3]; ring
  have hT2u : T2 = 1 + P0 * a1 + P0 ^ 2 * u2 + P0 ^ 3 * u3 := rfl
  have hc0 : d0 - 3 = 0 := by simp only [d0]; ring
  have hc1 : d1 - a1 * d0 - 3 * a1 = 0 := by simp only [d0, d1]; ring
  have hc2 : d2 - a1 * d1 + u2 * d0 - 3 * u2 = 0 := by
    simp only [d0, d1, d2, u2, v2, w2]; ring
  have hc3 : d3 - a1 * d2 + u2 * d1 - u3 * d0 - 3 * u3 = 0 := by
    simp only [d0, d1, d2, d3, u2, u3, v2, v3, w2, w3]; ring
  rw [hD, hT1u, hT2u]
  simp only [remTot]
  linear_combination hc0 + P0 * hc1 + P0 ^ 2 * hc2 + P0 ^ 3 * hc3

/-- Exact `2`-adic evaluation of `closedFactor M` modulo `16` for `2 ^ (2 * b) = 3 * M + 1`
(`b ≥ 1`): `closedFactor M ≡ 11 = 3 + 8 (mod 16)` in `ℤ_{(2)}`. -/
private lemma closedFactor_mod_16_two {b M : ℕ} (hb : 1 ≤ b) (hq : 2 ^ (2 * b) = 3 * M + 1) :
    IsPadicZeroMod 2 4 (closedFactor M - 11) := by
  set q : ℕ := 2 ^ (2 * b)
  have hqM : 3 * M + 1 = q := hq.symm
  have hM_odd : Odd M := by
    induction b generalizing M with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · have hM1 : M = 1 := by simp only [q] at hqM; omega
        rw [hM1]; exact odd_one
      · have hprev : 3 ∣ 2 ^ (2 * (k + 1)) - 1 := by
          have : 4 * (2 ^ (2 * (k + 1)) - 1) = 3 * (M - 1) := by
            have h4 : 2 ^ (2 * (k + 1 + 1)) = 4 * 2 ^ (2 * (k + 1)) := by ring
            have hpos : 1 ≤ 2 ^ (2 * (k + 1)) := Nat.one_le_pow _ _ (by omega)
            simp only [q] at hqM; omega
          exact (by norm_num : Nat.Coprime 3 4).dvd_of_dvd_mul_left ⟨M - 1, this⟩
        rcases hprev with ⟨M', hM'⟩
        have hpos : 1 ≤ 2 ^ (2 * (k + 1)) := Nat.one_le_pow _ _ (by omega)
        have hq' : 2 ^ (2 * (k + 1)) = 3 * M' + 1 := by omega
        have hrel : M = 4 * M' + 1 := by
          have h4 : 2 ^ (2 * (k + 1 + 1)) = 4 * 2 ^ (2 * (k + 1)) := by ring
          simp only [q] at hqM; omega
        rw [hrel]
        exact ⟨2 * M', by omega⟩
  -- Helper: `∏_{j = 1}^L (1 + c * q / j)` modulo `16` by keeping only the few indices with
  -- `c * q / j ≢ 0 (mod 16)`.
  have prod_filter_mod16 : ∀ (L c : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 L →
      (∀ j ∈ Finset.Icc 1 L, j ∉ S → IsPadicZeroMod 2 4 (((c * q : ℕ) : ℚ) / (j : ℚ))) →
      (∀ j ∈ S, IsPadicZeroMod 2 0 (((c * q : ℕ) : ℚ) / (j : ℚ))) →
      IsPadicZeroMod 2 4
        ((∏ j ∈ Finset.Icc 1 L, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) -
          ∏ j ∈ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) := by
    intro L c S hsub hrest hS0
    have hsplit : (∏ j ∈ Finset.Icc 1 L, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) =
        (∏ j ∈ Finset.Icc 1 L \ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) *
          ∏ j ∈ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ)) := (Finset.prod_sdiff hsub).symm
    rw [hsplit]
    have hrew : (∏ j ∈ Finset.Icc 1 L \ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) *
        (∏ j ∈ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) -
        (∏ j ∈ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) =
        ((∏ j ∈ Finset.Icc 1 L \ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) - 1) *
          (∏ j ∈ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) := by ring
    rw [hrew]
    have hunit : IsPadicZeroMod 2 0 (∏ j ∈ S, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) :=
      isPadicZeroMod_prod_zero 2 S _ fun j hj =>
        isPadicZeroMod_add (isPadicZeroMod_one 2) (hS0 j hj)
    have htail : ∀ T : Finset ℕ,
        (∀ j ∈ T, IsPadicZeroMod 2 4 (((c * q : ℕ) : ℚ) / (j : ℚ))) →
        IsPadicZeroMod 2 4 ((∏ j ∈ T, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))) - 1) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, sub_self]; exact isPadicZeroMod_zero 2 4
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        set x : ℚ := ((c * q : ℕ) : ℚ) / (a : ℚ)
        set P : ℚ := ∏ j ∈ T, (1 + ((c * q : ℕ) : ℚ) / (j : ℚ))
        have hx : IsPadicZeroMod 2 4 x := hT a (Finset.mem_insert_self a T)
        have hP : IsPadicZeroMod 2 4 (P - 1) :=
          ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
        have hr : (1 + x) * P - 1 = (1 + x) * (P - 1) + x := by ring
        rw [hr]
        refine isPadicZeroMod_add ?_ hx
        have h1x : IsPadicZeroMod 2 0 (1 + x) :=
          isPadicZeroMod_add (isPadicZeroMod_one 2) (isPadicZeroMod_mono (by omega) hx)
        simpa only [zero_add] using isPadicZeroMod_mul h1x hP
    have ht := htail (Finset.Icc 1 L \ S) fun j hj => by
      rw [Finset.mem_sdiff] at hj
      exact hrest j hj.1 hj.2
    simpa only [add_zero] using isPadicZeroMod_mul ht hunit
  -- Valuation helper: if `j = 2^v * u` with `u` odd and `2 * b ≥ v + e`, then `2^e ∣ q / j`.
  have val_cq_div : ∀ (j e d : ℕ), 1 ≤ j → 1 ≤ e → e ≤ 2 * b + d →
      (2 ^ (2 * b + d - (e - 1)) ∣ j → False) →
      IsPadicZeroMod 2 e (((2 ^ d * q : ℕ) : ℚ) / (j : ℚ)) := by
    intro j e d hj1 he1 hed hnd
    have hj0 : j ≠ 0 := by omega
    set v : ℕ := j.factorization 2
    rcases Nat.ordProj_dvd j 2 with ⟨u, hu⟩
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; omega
    have hcop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2u => by
      rcases h2u with ⟨w, rfl⟩
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hj0).mp
        ⟨w, by rw [hu, pow_succ, mul_assoc]⟩
      omega
    have hve : e + v ≤ 2 * b + d := by
      by_contra hlt
      have hge : 2 * b + d - (e - 1) ≤ v := by omega
      exact hnd ((Nat.pow_dvd_pow 2 hge).trans ⟨u, hu⟩)
    rw [isPadicZeroMod_iff]
    refine ⟨((2 ^ (2 * b + d - v - e) : ℕ) : ℤ), (u : ℤ), by omega,
      Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
    have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
    have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    have hexp : d + 2 * b = e + (2 * b + d - v - e) + v := by omega
    change ((2 ^ d * 2 ^ (2 * b) : ℕ) : ℚ) / (j : ℚ) = _
    rw [← pow_add, hu]
    conv_lhs => rw [hexp, pow_add, pow_add]
    simp only [v]; push_cast; field_simp
  -- Direct case `b = 1` (`q = 4, M = 1`): instant `norm_num`.
  rcases Nat.eq_or_lt_of_le hb with rfl | hb2
  · have hM1 : M = 1 := by simp only [q] at hqM; omega
    rw [hM1]
    have hcf1 : closedFactor 1 - 11 = ((-896 : ℤ) : ℚ) := by
      unfold closedFactor
      change (Nat.choose 3 1 : ℚ) *
        (4 * (Nat.choose 6 2 : ℚ) -
          (Nat.choose 8 4 : ℚ) / 2 * (Nat.choose 10 2 : ℚ) / (Nat.choose 5 1 : ℚ) +
          4 * ((-1 : ℚ) ^ 1 - 1) * (Nat.choose 5 1 : ℚ)) - 11 = ((-896 : ℤ) : ℚ)
      rw [show Nat.choose 3 1 = 3 from rfl, show Nat.choose 6 2 = 15 from rfl,
        show Nat.choose 8 4 = 70 from rfl, show Nat.choose 10 2 = 45 from rfl,
        show Nat.choose 5 1 = 5 from rfl]
      push_cast; norm_num
    rw [hcf1]
    exact isPadicZeroMod_intCast 2 4 (-896) ⟨-56, by norm_num⟩
  -- Now `b ≥ 2`, so `2 * b ≥ 4` and `q = 2 ^ (2 * b) ≥ 16`.
  have h2b4 : 4 ≤ 2 * b := by omega
  have hpow_split : ∀ k : ℕ, k ≤ 2 * b → q = 2 ^ k * 2 ^ (2 * b - k) := fun k hk => by
    simp only [q, ← pow_add, Nat.add_sub_of_le hk]
  set t : ℕ := 2 ^ (2 * b - 3)
  have ht_ge2 : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ (2 * b - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa only [pow_one, t] using this
  have ht_pos : 0 < t := by omega
  have hqt : q = 8 * t := by
    have := hpow_split 3 (by omega)
    simpa only [t, show (2 : ℕ) ^ 3 = 8 by norm_num] using this
  have hMt : 2 * t < M ∧ M < 3 * t := by omega
  have h2Mt : 5 * t ≤ 2 * M ∧ 2 * M < 6 * t := by omega
  have quot_eq : ∀ m : ℕ, 1 ≤ m → ((q : ℚ) / ((m * t : ℕ) : ℚ)) = 8 / (m : ℚ) := by
    intro m hm
    have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
    rw [hqt]; push_cast; field_simp
  -- Step 1: `C(q - 1, M) ≡ -(1 - 8) * (1 - 4) = -21 ≡ 11 (mod 16)` via `m ∈ {1, 2}`.
  have hC_qm1 : IsPadicZeroMod 2 4 ((Nat.choose (q - 1) M : ℚ) - 11) := by
    rw [choose_sub_one_eq_prod q M (by omega), hM_odd.neg_one_pow]
    set S : Finset ℕ := {1 * t, 2 * t}
    have hne12 : 1 * t ≠ 2 * t := by omega
    have hsub : S ⊆ Finset.Icc 1 M := by
      intro j hj; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Icc]; rcases hj with rfl | rfl <;> omega
    -- Same filter lemma for `1 - q / j`:
    have htail : ∀ T : Finset ℕ,
        (∀ j ∈ T, IsPadicZeroMod 2 4 ((q : ℚ) / (j : ℚ))) →
        IsPadicZeroMod 2 4 ((∏ j ∈ T, (1 - (q : ℚ) / (j : ℚ))) - 1) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, sub_self]; exact isPadicZeroMod_zero 2 4
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have hx := hT a (Finset.mem_insert_self a T)
        have hP := ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
        have hr : (1 - (q : ℚ) / (a : ℚ)) * (∏ j ∈ T, (1 - (q : ℚ) / (j : ℚ))) - 1 =
            (1 - (q : ℚ) / (a : ℚ)) * ((∏ j ∈ T, (1 - (q : ℚ) / (j : ℚ))) - 1) -
              (q : ℚ) / (a : ℚ) := by ring
        rw [hr]
        refine isPadicZeroMod_sub ?_ hx
        have h1x := isPadicZeroMod_sub (isPadicZeroMod_one 2) (isPadicZeroMod_mono (by omega) hx)
        simpa only [zero_add] using isPadicZeroMod_mul h1x hP
    have hrest : ∀ j ∈ Finset.Icc 1 M \ S, IsPadicZeroMod 2 4 ((q : ℚ) / (j : ℚ)) := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_Icc, S, Finset.mem_insert,
        Finset.mem_singleton] at hj
      have := val_cq_div j 4 0 hj.1.1 (by omega) (by omega) fun hdvd => by
        rcases hdvd with ⟨m, hm⟩
        have hteq : 2 ^ (2 * b + 0 - (4 - 1)) = t := rfl
        rw [hteq, mul_comm] at hm
        have hpos_m : 1 ≤ m := by nlinarith
        have hlt_m : m < 3 := by nlinarith
        have hm1 : m = 1 ∨ m = 2 := by omega
        rcases hm1 with rfl | rfl <;> exact hj.2 (by simp only [hm, true_or, or_true])
      simpa only [pow_zero, one_mul] using this
    have hSval : ∏ j ∈ S, (1 - (q : ℚ) / (j : ℚ)) = 21 := by
      simp only [S, Finset.prod_pair hne12, quot_eq 1 (by omega), quot_eq 2 (by omega)]
      norm_num
    have hsp : (∏ j ∈ Finset.Icc 1 M, (1 - (q : ℚ) / (j : ℚ))) =
        (∏ j ∈ Finset.Icc 1 M \ S, (1 - (q : ℚ) / (j : ℚ))) *
          ∏ j ∈ S, (1 - (q : ℚ) / (j : ℚ)) := (Finset.prod_sdiff hsub).symm
    have hrew : (-1 : ℚ) * (∏ j ∈ Finset.Icc 1 M, (1 - (q : ℚ) / (j : ℚ))) - 11 =
        (-21 : ℚ) * ((∏ j ∈ Finset.Icc 1 M \ S, (1 - (q : ℚ) / (j : ℚ))) - 1) + (-32 : ℚ) := by
      rw [hsp, hSval]; ring
    rw [hrew]
    refine isPadicZeroMod_add ?_ (isPadicZeroMod_intCast 2 4 (-32) ⟨-2, by norm_num⟩)
    simpa only [zero_add] using
      isPadicZeroMod_mul (isPadicZeroMod_neg_ofNat 2 21) (htail _ hrest)
  -- 2) `C(q + M, M) ≡ 13 (mod 16)` (`(1 + 8)*(1 + 4) = 45 ≡ 13 (mod 16)`)
  have hC_qM : IsPadicZeroMod 2 4 ((Nat.choose (q + M) M : ℚ) - 13) := by
    rw [choose_add_eq_prod q M]
    set S : Finset ℕ := {1 * t, 2 * t}
    have hne12 : 1 * t ≠ 2 * t := by omega
    have hsub : S ⊆ Finset.Icc 1 M := by
      intro j hj; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Icc]; rcases hj with rfl | rfl <;> omega
    have hpf := prod_filter_mod16 M 1 S hsub
      (fun j hj hnj => by
        rw [Finset.mem_Icc] at hj
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hnj
        have := val_cq_div j 4 0 hj.1 (by omega) (by omega) fun hdvd => by
          rcases hdvd with ⟨m, hm⟩
          have hteq : 2 ^ (2 * b + 0 - (4 - 1)) = t := rfl
          rw [hteq, mul_comm] at hm
          have hpos_m : 1 ≤ m := by nlinarith
          have hlt_m : m < 3 := by nlinarith
          have : m = 1 ∨ m = 2 := by omega
          rcases this with rfl | rfl <;> exact hnj (by simp only [hm, true_or, or_true])
        simpa only [pow_zero] using this)
      (fun j hj => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, one_mul] at hj ⊢
        rcases hj with rfl | rfl
        · have hq1 := quot_eq 1 (by omega); rw [one_mul] at hq1
          rw [hq1, show (8 : ℚ) / ((1 : ℕ) : ℚ) = 8 by norm_num]
          exact isPadicZeroMod_ofNat 2 8
        · rw [quot_eq 2 (by omega), show (8 : ℚ) / ((2 : ℕ) : ℚ) = 4 by norm_num]
          exact isPadicZeroMod_ofNat 2 4)
    have hSval : ∏ j ∈ S, (1 + ((1 * q : ℕ) : ℚ) / (j : ℚ)) = 45 := by
      have hq1 := quot_eq 1 (by omega); rw [one_mul] at hq1
      rw [Finset.prod_pair hne12]
      simp only [one_mul, hq1, quot_eq 2 (by omega)]; norm_num
    rw [hSval] at hpf
    simp only [one_mul] at hpf
    have h32 : IsPadicZeroMod 2 4 (32 : ℚ) := by
      simpa only [Int.cast_ofNat] using isPadicZeroMod_intCast 2 4 32 ⟨2, by norm_num⟩
    convert isPadicZeroMod_add hpf h32 using 1; ring
  -- Step 3: `C(q + 2*M, 2*M) ≡ 1 + 2 = 3 (mod 4)`, hence `4 * C(q + 2*M, 2*M) ≡ 12 (mod 16)`.
  have hC_q2M : IsPadicZeroMod 2 4 (4 * (Nat.choose (q + 2 * M) (2 * M) : ℚ) - 12) := by
    have h4 : IsPadicZeroMod 2 2 (4 : ℚ) := by
      simpa only [Int.cast_ofNat] using isPadicZeroMod_intCast 2 2 4 ⟨1, by norm_num⟩
    suffices hmod4 : IsPadicZeroMod 2 2 ((Nat.choose (q + 2 * M) (2 * M) : ℚ) - 3) by
      simpa only [show 2 + 2 = 4 from rfl,
        show (4 : ℚ) * ((Nat.choose (q + 2 * M) (2 * M) : ℚ) - 3) =
        4 * (Nat.choose (q + 2 * M) (2 * M) : ℚ) - 12 by ring] using isPadicZeroMod_mul h4 hmod4
    rw [choose_add_eq_prod q (2 * M)]
    set S : Finset ℕ := {4 * t}
    have hsub : S ⊆ Finset.Icc 1 (2 * M) := by
      intro j hj; rw [Finset.mem_singleton.mp hj, Finset.mem_Icc]; omega
    have htail : ∀ T : Finset ℕ,
        (∀ j ∈ T, IsPadicZeroMod 2 2 ((q : ℚ) / (j : ℚ))) →
        IsPadicZeroMod 2 2 ((∏ j ∈ T, (1 + (q : ℚ) / (j : ℚ))) - 1) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, sub_self]; exact isPadicZeroMod_zero 2 2
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have hx := hT a (Finset.mem_insert_self a T)
        have hP := ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
        have hr : (1 + (q : ℚ) / (a : ℚ)) * (∏ j ∈ T, (1 + (q : ℚ) / (j : ℚ))) - 1 =
            (1 + (q : ℚ) / (a : ℚ)) * ((∏ j ∈ T, (1 + (q : ℚ) / (j : ℚ))) - 1) +
              (q : ℚ) / (a : ℚ) := by ring
        rw [hr]
        refine isPadicZeroMod_add ?_ hx
        have h1x := isPadicZeroMod_add (isPadicZeroMod_one 2) (isPadicZeroMod_mono (by omega) hx)
        simpa only [zero_add] using isPadicZeroMod_mul h1x hP
    have hrest : ∀ j ∈ Finset.Icc 1 (2 * M) \ S, IsPadicZeroMod 2 2 ((q : ℚ) / (j : ℚ)) := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_Icc, S, Finset.mem_singleton] at hj
      have := val_cq_div j 2 0 hj.1.1 (by omega) (by omega) fun hdvd => by
        rcases hdvd with ⟨m, hm⟩
        have h4t : 2 ^ (2 * b + 0 - (2 - 1)) = 4 * t := by
          have : 2 * b - 1 = 2 + (2 * b - 3) := by omega
          simp only [t, Nat.add_zero, show 2 - 1 = 1 from rfl, this, pow_add]; ring
        rw [h4t] at hm
        have hm1 : m = 1 := by nlinarith
        exact hj.2 (by rw [hm, hm1, mul_one])
      simpa only [pow_zero, one_mul] using this
    have hsp : (∏ j ∈ Finset.Icc 1 (2 * M), (1 + (q : ℚ) / (j : ℚ))) =
        (∏ j ∈ Finset.Icc 1 (2 * M) \ S, (1 + (q : ℚ) / (j : ℚ))) *
          ∏ j ∈ S, (1 + (q : ℚ) / (j : ℚ)) := (Finset.prod_sdiff hsub).symm
    have hSval : ∏ j ∈ S, (1 + (q : ℚ) / (j : ℚ)) = 3 := by
      simp only [S, Finset.prod_singleton, quot_eq 4 (by omega)]; norm_num
    rw [hsp, hSval]
    have hr : (∏ j ∈ Finset.Icc 1 (2 * M) \ S, (1 + (q : ℚ) / (j : ℚ))) * 3 - 3 =
        3 * ((∏ j ∈ Finset.Icc 1 (2 * M) \ S, (1 + (q : ℚ) / (j : ℚ))) - 1) := by ring
    rw [hr]
    simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat 2 3) (htail _ hrest)
  -- Step 4: `C(2*q + 2*M, 2*M) ≡ (1 + 8) * (1 + 4) = 45 ≡ 13 (mod 16)` via `{2*t, 4*t}`.
  have hC_2q2M : IsPadicZeroMod 2 4 ((Nat.choose (2 * q + 2 * M) (2 * M) : ℚ) - 13) := by
    rw [choose_add_eq_prod (2 * q) (2 * M)]
    set S : Finset ℕ := {2 * t, 4 * t}
    have hne : 2 * t ≠ 4 * t := by omega
    have hsub : S ⊆ Finset.Icc 1 (2 * M) := by
      intro j hj; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Icc]; rcases hj with rfl | rfl <;> omega
    have h2t : 2 ^ (2 * b + 1 - (4 - 1)) = 2 * t := by
      have : 2 * b + 1 - 3 = 1 + (2 * b - 3) := by omega
      simp only [t, show 4 - 1 = 3 from rfl, this, pow_add]; ring
    have hpf := prod_filter_mod16 (2 * M) 2 S hsub
      (fun j hj hnj => by
        rw [Finset.mem_Icc] at hj
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hnj
        have := val_cq_div j 4 1 hj.1 (by omega) (by omega) fun hdvd => by
          rcases hdvd with ⟨m, hm⟩
          rw [h2t] at hm
          have hpos_m : 1 ≤ m := by nlinarith
          have hlt_m : m < 3 := by nlinarith
          have : m = 1 ∨ m = 2 := by omega
          rcases this with rfl | rfl
          · exact hnj (Or.inl (by omega))
          · exact hnj (Or.inr (by omega))
        simpa only [pow_one] using this)
      (fun j hj => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · have : ((2 * q : ℕ) : ℚ) / ((2 * t : ℕ) : ℚ) = 8 := by
            have htq : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
            rw [hqt]; push_cast; field_simp
          rw [this]; exact isPadicZeroMod_ofNat 2 8
        · have : ((2 * q : ℕ) : ℚ) / ((4 * t : ℕ) : ℚ) = 4 := by
            have htq : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
            rw [hqt]; push_cast; field_simp; ring
          rw [this]; exact isPadicZeroMod_ofNat 2 4)
    have hSval : ∏ j ∈ S, (1 + ((2 * q : ℕ) : ℚ) / (j : ℚ)) = 45 := by
      have htq : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      simp only [S, Finset.prod_pair hne, hqt]; push_cast; field_simp; norm_num
    rw [hSval] at hpf
    have h32 : IsPadicZeroMod 2 4 (32 : ℚ) := by
      simpa only [Int.cast_ofNat] using isPadicZeroMod_intCast 2 4 32 ⟨2, by norm_num⟩
    convert isPadicZeroMod_add hpf h32 using 1; ring
  -- 5) `C(2*q, q) / 2 ≡ 3 (mod 16)` (multiples of `t` in `[1, q - 1]` are `m*t` for `m = 1..7`)
  have hC_2q : IsPadicZeroMod 2 4 ((Nat.choose (2 * q) q : ℚ) / 2 - 3) := by
    have hhalf : (Nat.choose (2 * q) q : ℚ) / 2 = (Nat.choose (q + (q - 1)) (q - 1) : ℚ) := by
      have hc := choose_two_mul_eq_two_mul q (by omega)
      have ha : 2 * q - 1 = q + (q - 1) := by omega
      rw [ha] at hc
      have hcq : (Nat.choose (2 * q) q : ℚ) = 2 * (Nat.choose (q + (q - 1)) (q - 1) : ℚ) := by
        exact_mod_cast hc
      linarith
    rw [hhalf, choose_add_eq_prod q (q - 1)]
    set S : Finset ℕ := (Finset.Icc (1 : ℕ) 7).image (fun m => m * t)
    have hinj : Function.Injective (fun m : ℕ => m * t) := fun a1 a2 h =>
      Nat.eq_of_mul_eq_mul_right ht_pos h
    have hsub : S ⊆ Finset.Icc 1 (q - 1) := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      rw [Finset.mem_Icc] at hm ⊢
      have : m * t ≤ 7 * t := Nat.mul_le_mul_right t hm.2
      exact ⟨by nlinarith, by omega⟩
    have hpf := prod_filter_mod16 (q - 1) 1 S hsub
      (fun j hj hnj => by
        rw [Finset.mem_Icc] at hj
        have := val_cq_div j 4 0 hj.1 (by omega) (by omega) fun hdvd => by
          rcases hdvd with ⟨m, hm⟩
          have hteq : 2 ^ (2 * b + 0 - (4 - 1)) = t := rfl
          rw [hteq, mul_comm] at hm
          have hlt8 : m * t < 8 * t := by omega
          have hm_bounds : 1 ≤ m ∧ m ≤ 7 := ⟨by nlinarith, by nlinarith⟩
          exact hnj (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr hm_bounds, hm.symm⟩)
        simpa only [pow_zero] using this)
      (fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        rw [Finset.mem_Icc] at hm
        simp only [one_mul, quot_eq m hm.1]
        have hm1 : 1 ≤ m := hm.1
        have hm7 : m ≤ 7 := hm.2
        interval_cases m
        · norm_num; exact isPadicZeroMod_ofNat 2 8
        · norm_num; exact isPadicZeroMod_ofNat 2 4
        · rw [isPadicZeroMod_iff]; exact ⟨8, 3, by norm_num, ⟨-1, 1, by norm_num⟩, by norm_num⟩
        · norm_num; exact isPadicZeroMod_ofNat 2 2
        · rw [isPadicZeroMod_iff]; exact ⟨8, 5, by norm_num, ⟨-2, 1, by norm_num⟩, by norm_num⟩
        · rw [isPadicZeroMod_iff]; exact ⟨4, 3, by norm_num, ⟨-1, 1, by norm_num⟩, by norm_num⟩
        · rw [isPadicZeroMod_iff]; exact ⟨8, 7, by norm_num, ⟨-3, 1, by norm_num⟩, by norm_num⟩)
    have hSprod : ∏ j ∈ S, (1 + ((1 * q : ℕ) : ℚ) / (j : ℚ)) =
        ∏ m ∈ Finset.Icc (1 : ℕ) 7, (1 + (8 : ℚ) / (m : ℚ)) := by
      rw [Finset.prod_image (fun x _ y _ h => hinj h)]
      refine Finset.prod_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      simp only [one_mul, quot_eq m hm.1]
    have hSmod :
        IsPadicZeroMod 2 4 ((∏ m ∈ Finset.Icc (1 : ℕ) 7, (1 + (8 : ℚ) / (m : ℚ))) - 3) := by
      have hev : (∏ m ∈ Finset.Icc (1 : ℕ) 7, (1 + (8 : ℚ) / (m : ℚ))) - 3 = 6432 := by
        have h7' : (∏ m ∈ Finset.Icc (1 : ℕ) 7, (1 + (8 : ℚ) / (m : ℚ))) =
            ∏ r ∈ Finset.range 7, (1 + (8 : ℚ) / ((r + 1 : ℕ) : ℚ)) := by
          refine (Finset.prod_bij (fun r _ => r + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
          · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
          · intro r1 _ r2 _ h; omega
          · intro m hm; rw [Finset.mem_Icc] at hm
            exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        rw [h7']
        simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
        push_cast; norm_num
      rw [hev]
      exact isPadicZeroMod_intCast 2 4 6432 ⟨402, by norm_num⟩
    rw [hSprod] at hpf
    simp only [one_mul] at hpf
    simpa only [sub_add_sub_cancel] using isPadicZeroMod_add hpf hSmod
  -- 6) `-8 * C(q + M, M) ≡ 8 (mod 16)` since `C(q + M, M) ≡ 13 ≡ 1 (mod 2)`.
  have h8 : IsPadicZeroMod 2 4 (-8 * (Nat.choose (q + M) M : ℚ) - 8) := by
    have hr : -8 * (Nat.choose (q + M) M : ℚ) - 8 =
        (-8 : ℚ) * ((Nat.choose (q + M) M : ℚ) - 13) + (-112 : ℚ) := by ring
    rw [hr]
    refine isPadicZeroMod_add ?_ (isPadicZeroMod_intCast 2 4 (-112) ⟨-7, by norm_num⟩)
    simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_neg_ofNat 2 8) hC_qM
  -- Assemble `closedFactor M ≡ 11 * (12 - 3 * 13 / 13 + 8) = 11 * 17 = 187 ≡ 11 (mod 16)`.
  unfold closedFactor
  dsimp only
  rw [hqM, hM_odd.neg_one_pow]
  have h4neg : (4 : ℚ) * (-1 - 1) = -8 := by norm_num
  rw [h4neg]
  set B1 : ℚ := (Nat.choose (q - 1) M : ℚ)
  set B2 : ℚ := (Nat.choose (q + M) M : ℚ)
  set B3 : ℚ := 4 * (Nat.choose (q + 2 * M) (2 * M) : ℚ)
  set B4 : ℚ := (Nat.choose (2 * q + 2 * M) (2 * M) : ℚ)
  set B5 : ℚ := (Nat.choose (2 * q) q : ℚ) / 2
  have hB2_inv : IsPadicZeroMod 2 0 B2⁻¹ := by
    have h1 : IsPadicZeroMod 2 1 (B2 - 1) := by
      have ha := isPadicZeroMod_mono (by omega : 1 ≤ 4) hC_qM
      have hb : IsPadicZeroMod 2 1 (12 : ℚ) := by
        simpa only [Int.cast_ofNat] using isPadicZeroMod_intCast 2 1 12 ⟨6, by norm_num⟩
      simpa only [show B2 - 13 + 12 = B2 - 1 by ring] using isPadicZeroMod_add ha hb
    rw [show B2 = 1 + (B2 - 1) by ring]
    exact isPadicZeroMod_inv_one_add 2 Nat.prime_two h1
  have hquot : IsPadicZeroMod 2 4 (B5 * B4 / B2 - 3) := by
    have hr : B5 * B4 / B2 - 3 =
        B2⁻¹ * (B5 * (B4 - 13) + (B5 - 3) * 13 - 3 * (B2 - 13)) := by
      have hB2_nz : B2 ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp; ring
    rw [hr]
    have hB5_0 : IsPadicZeroMod 2 0 B5 := by
      have ha := isPadicZeroMod_mono (by omega : 0 ≤ 4) hC_2q
      simpa only [sub_add_cancel] using isPadicZeroMod_add ha (isPadicZeroMod_ofNat 2 3)
    have p1 : IsPadicZeroMod 2 4 (B5 * (B4 - 13)) := by
      simpa only [zero_add] using isPadicZeroMod_mul hB5_0 hC_2q2M
    have p2 : IsPadicZeroMod 2 4 ((B5 - 3) * 13) := by
      simpa only [add_zero] using isPadicZeroMod_mul hC_2q (isPadicZeroMod_ofNat 2 13)
    have p3 : IsPadicZeroMod 2 4 (3 * (B2 - 13)) := by
      simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat 2 3) hC_qM
    simpa only [zero_add] using
      isPadicZeroMod_mul hB2_inv (isPadicZeroMod_sub (isPadicZeroMod_add p1 p2) p3)
  set Br : ℚ := B3 - B5 * B4 / B2 + -8 * B2
  have hBr : IsPadicZeroMod 2 4 (Br - 17) := by
    have hr : Br - 17 = (B3 - 12) - (B5 * B4 / B2 - 3) + (-8 * B2 - 8) := by
      simp only [Br]; ring
    rw [hr]
    exact isPadicZeroMod_add (isPadicZeroMod_sub hC_q2M hquot) h8
  have hfin : B1 * Br - 11 = B1 * (Br - 17) + (B1 - 11) * 17 + 176 := by ring
  rw [hfin]
  have tA : IsPadicZeroMod 2 4 (B1 * (Br - 17)) := by
    simpa only [zero_add, Int.cast_natCast] using
      isPadicZeroMod_mul (isPadicZeroMod_of_int 2 (Nat.choose (q - 1) M)) hBr
  have tB : IsPadicZeroMod 2 4 ((B1 - 11) * 17) := by
    simpa only [add_zero] using isPadicZeroMod_mul hC_qm1 (isPadicZeroMod_ofNat 2 17)
  have tC : IsPadicZeroMod 2 4 (176 : ℚ) := by
    simpa only [Int.cast_ofNat] using isPadicZeroMod_intCast 2 4 176 ⟨11, by norm_num⟩
  exact isPadicZeroMod_add (isPadicZeroMod_add tA tB) tC

/-! ### Section 4: Valuation of the square sum and Sun's prime-power supercongruence -/

/-- Even-part binomial difference `c_r(q) = binom(q, r) + binom(-q, r)` (`c_0 = 2`, `c_1 = 0`). -/
private def evenBinomDiff (q r : ℕ) : ℤ :=
  intBinom (q : ℤ) r + intBinom (-(q : ℤ)) r

/-- Chu-Vandermonde expansion of the second difference `Δ² f_k`: for every `M k : ℕ` with
`q = 3 * M + 1`, `(-1)^k * C(2*M + k, k) - 2 * C(M, k) + C(4*M + 1, k) =
∑_{r = 2}^k C(M, k - r) * evenBinomDiff q r`. -/
private lemma second_diff_vandermonde (M k : ℕ) :
    (-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
        2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ) =
      ∑ r ∈ Finset.Icc 2 k, (Nat.choose M (k - r) : ℤ) * evenBinomDiff (3 * M + 1) r := by
  set q : ℕ := 3 * M + 1
  have h1 : (Nat.choose (4 * M + 1) k : ℤ) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose M (k - r) : ℤ) * intBinom (q : ℤ) r := by
    have hv := intBinom_vandermonde (q : ℤ) (M : ℤ) k
    have ha : (q : ℤ) + (M : ℤ) = ((4 * M + 1 : ℕ) : ℤ) := by omega
    rw [ha, intBinom_natCast] at hv
    rw [← hv]
    exact Finset.sum_congr rfl fun r _ => by rw [intBinom_natCast, intBinom_natCast, mul_comm]
  have h2 : (-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose M (k - r) : ℤ) * intBinom (-(q : ℤ)) r := by
    have hv := intBinom_vandermonde (-(q : ℤ)) (M : ℤ) k
    have ha : -(q : ℤ) + (M : ℤ) = -((2 * M + 1 : ℕ) : ℤ) := by omega
    rw [ha, intBinom_neg_natCast (2 * M + 1) k (by omega), Nat.add_sub_cancel] at hv
    rw [← hv]
    exact Finset.sum_congr rfl fun r _ => by rw [intBinom_natCast, mul_comm]
  have hsum : (-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose M (k - r) : ℤ) * evenBinomDiff q r := by
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [evenBinomDiff]; ring
  have hc0 : evenBinomDiff q 0 = 2 := by
    simp only [evenBinomDiff, intBinom_natCast, intBinom_neg_natCast q 0 (by omega),
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    norm_num
  have hc1 : evenBinomDiff q 1 = 0 := by
    simp only [evenBinomDiff, intBinom_natCast, intBinom_neg_natCast q 1 (by omega),
      Nat.choose_one_right, pow_one, show q - 1 + 1 = q by omega]
    ring
  rcases k with _ | _ | m
  · have hemp : Finset.Icc 2 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hc0] at hsum
    rw [hemp, Finset.sum_empty]; linarith
  · have hemp : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hc0, hc1] at hsum
    simp only [Nat.sub_zero, mul_zero, add_zero, hemp, Finset.sum_empty] at hsum ⊢
    linarith
  · have hsplit : Finset.range (m + 3) = insert 0 (insert 1 (Finset.Icc 2 (m + 2))) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hn0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (m + 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn1 : (1 : ℕ) ∉ Finset.Icc 2 (m + 2) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hn0, Finset.sum_insert hn1, hc0, hc1] at hsum
    simp only [Nat.sub_zero, mul_zero, zero_add] at hsum
    linarith

/-- Symmetric product difference congruence: if `x_j ≡ 0 (mod p ^ e)` for all `j ∈ s`, then
`∏_{j ∈ s} (1 + x_j) - ∏_{j ∈ s} (1 - x_j) ≡ 0 (mod p ^ e)` (and `mod 2 ^ (e + 1)` when `p = 2`
and `e ≥ 1`). -/
private lemma prod_add_sub_prod_sub_padic {p e : ℕ} (s : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ j ∈ s, IsPadicZeroMod p e (x j)) :
    IsPadicZeroMod p e ((∏ j ∈ s, (1 + x j)) - ∏ j ∈ s, (1 - x j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact isPadicZeroMod_zero p e
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    set P1 : ℚ := ∏ j ∈ s, (1 + x j)
    set P2 : ℚ := ∏ j ∈ s, (1 - x j)
    have hxa : IsPadicZeroMod p e (x a) := hx a (Finset.mem_insert_self a s)
    have hih : IsPadicZeroMod p e (P1 - P2) := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hP1 : IsPadicZeroMod p 0 P1 := isPadicZeroMod_prod_zero p s _ fun j hj =>
      isPadicZeroMod_add (isPadicZeroMod_one p)
        (isPadicZeroMod_mono (Nat.zero_le e) (hx j (Finset.mem_insert_of_mem hj)))
    have hP2 : IsPadicZeroMod p 0 P2 := isPadicZeroMod_prod_zero p s _ fun j hj =>
      isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mono (Nat.zero_le e) (hx j (Finset.mem_insert_of_mem hj)))
    have hr : (1 + x a) * P1 - (1 - x a) * P2 = (P1 - P2) + x a * (P1 + P2) := by ring
    rw [hr]
    refine isPadicZeroMod_add hih ?_
    simpa only [add_zero] using isPadicZeroMod_mul hxa (isPadicZeroMod_add hP1 hP2)

private lemma prod_add_sub_prod_sub_two {e : ℕ} (he : 1 ≤ e) (s : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ j ∈ s, IsPadicZeroMod 2 e (x j)) :
    IsPadicZeroMod 2 (e + 1) ((∏ j ∈ s, (1 + x j)) - ∏ j ∈ s, (1 - x j)) := by
  have hsum_even : ∀ T : Finset ℕ, (∀ j ∈ T, IsPadicZeroMod 2 1 (x j)) →
      IsPadicZeroMod 2 1 ((∏ j ∈ T, (1 + x j)) + ∏ j ∈ T, (1 - x j)) := by
    intro T hT
    have hprod1 : ∀ U : Finset ℕ, (∀ j ∈ U, IsPadicZeroMod 2 1 (x j)) →
        IsPadicZeroMod 2 1 ((∏ j ∈ U, (1 + x j)) - 1) ∧
        IsPadicZeroMod 2 1 ((∏ j ∈ U, (1 - x j)) - 1) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, sub_self]
        exact ⟨isPadicZeroMod_zero 2 1, isPadicZeroMod_zero 2 1⟩
      | @insert a U ha ihU =>
        rcases ihU (fun j hj => hU j (Finset.mem_insert_of_mem hj)) with ⟨ih1, ih2⟩
        have hxa := hU a (Finset.mem_insert_self a U)
        have hxa0 := isPadicZeroMod_mono (Nat.zero_le 1) hxa
        simp only [Finset.prod_insert ha]
        refine ⟨?_, ?_⟩
        · rw [show (1 + x a) * (∏ j ∈ U, (1 + x j)) - 1 =
            (1 + x a) * ((∏ j ∈ U, (1 + x j)) - 1) + x a by ring]
          refine isPadicZeroMod_add ?_ hxa
          simpa only [zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_add (isPadicZeroMod_one 2) hxa0) ih1
        · rw [show (1 - x a) * (∏ j ∈ U, (1 - x j)) - 1 =
            (1 - x a) * ((∏ j ∈ U, (1 - x j)) - 1) - x a by ring]
          refine isPadicZeroMod_sub ?_ hxa
          simpa only [zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_sub (isPadicZeroMod_one 2) hxa0) ih2
    rcases hprod1 T hT with ⟨hp1, hp2⟩
    have hr : (∏ j ∈ T, (1 + x j)) + (∏ j ∈ T, (1 - x j)) =
        ((∏ j ∈ T, (1 + x j)) - 1) + ((∏ j ∈ T, (1 - x j)) - 1) + 2 := by ring
    rw [hr]
    exact isPadicZeroMod_add (isPadicZeroMod_add hp1 hp2)
      (by simpa only [Int.cast_ofNat] using
        isPadicZeroMod_intCast 2 1 2 (by simp only [pow_one]; exact dvd_refl 2))
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact isPadicZeroMod_zero 2 (e + 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    set P1 : ℚ := ∏ j ∈ s, (1 + x j)
    set P2 : ℚ := ∏ j ∈ s, (1 - x j)
    have hxa : IsPadicZeroMod 2 e (x a) := hx a (Finset.mem_insert_self a s)
    have hih : IsPadicZeroMod 2 (e + 1) (P1 - P2) :=
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hse : IsPadicZeroMod 2 1 (P1 + P2) :=
      hsum_even s fun j hj => isPadicZeroMod_mono he (hx j (Finset.mem_insert_of_mem hj))
    have hr : (1 + x a) * P1 - (1 - x a) * P2 = (P1 - P2) + x a * (P1 + P2) := by ring
    rw [hr]
    exact isPadicZeroMod_add hih (isPadicZeroMod_mul hxa hse)

/-- Exact product formula for `evenBinomDiff q r` (`1 ≤ r ≤ q`). -/
private lemma evenBinomDiff_eq_prod (q r : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    (evenBinomDiff q r : ℚ) = (-1 : ℚ) ^ r * ((q : ℚ) / (r : ℚ)) *
      ((∏ j ∈ Finset.Icc 1 (r - 1), (1 + (q : ℚ) / (j : ℚ))) -
        ∏ j ∈ Finset.Icc 1 (r - 1), (1 - (q : ℚ) / (j : ℚ))) := by
  unfold evenBinomDiff
  push_cast
  rw [intBinom_natCast, intBinom_neg_natCast q r (by omega)]
  push_cast
  have hpos : (Nat.choose q r : ℚ) =
      ((q : ℚ) / (r : ℚ)) * (Nat.choose (q - 1) (r - 1) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (q - 1) (r - 1)
    rw [show q - 1 + 1 = q by omega, show r - 1 + 1 = r by omega] at h
    have hq : (q : ℚ) * (Nat.choose (q - 1) (r - 1) : ℚ) =
        (Nat.choose q r : ℚ) * (r : ℚ) := by exact_mod_cast h
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [div_mul_eq_mul_div, eq_div_iff hr0]
    linarith
  have hneg : (Nat.choose (q - 1 + r) r : ℚ) =
      ((q : ℚ) / (r : ℚ)) * (Nat.choose (q + (r - 1)) (r - 1) : ℚ) := by
    have h := Nat.choose_succ_right_eq (q + (r - 1)) (r - 1)
    rw [show r - 1 + 1 = r by omega, show q + (r - 1) - (r - 1) = q by omega] at h
    have hq : (Nat.choose (q + (r - 1)) (r - 1) : ℚ) * (q : ℚ) =
        (Nat.choose (q - 1 + r) r : ℚ) * (r : ℚ) := by
      rw [show q - 1 + r = q + (r - 1) by omega]; exact_mod_cast h.symm
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [div_mul_eq_mul_div, eq_div_iff hr0]
    linarith
  rw [hpos, hneg, choose_sub_one_eq_prod q (r - 1) (by omega), choose_add_eq_prod q (r - 1)]
  have hpow : (-1 : ℚ) ^ (r - 1) = -((-1 : ℚ) ^ r) := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  ring

private lemma isPadicZeroMod_pow_div_exact {p a : ℕ} (hp : p.Prime) (j : ℕ)
    (hj1 : 1 ≤ j) (hjq : j < p ^ a) :
    IsPadicZeroMod p (a - j.factorization p) (((p ^ a : ℕ) : ℚ) / (j : ℚ)) := by
  have hj0 : j ≠ 0 := by omega
  set v : ℕ := j.factorization p
  rcases Nat.ordProj_dvd j p with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; omega
  have hcop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr fun hpu => by
    rcases hpu with ⟨w, rfl⟩
    have hle := (hp.pow_dvd_iff_le_factorization hj0).mp ⟨w, by rw [hu, pow_succ, mul_assoc]⟩
    omega
  have hva : v < a := by
    by_contra hge
    push Not at hge
    have h1 : p ^ a ≤ p ^ v := Nat.pow_le_pow_right hp.pos hge
    have h2 : p ^ v ≤ j := Nat.le_of_dvd (by omega) ⟨u, hu⟩
    omega
  rw [isPadicZeroMod_iff]
  refine ⟨1, (u : ℤ), by omega, Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
  have hpv : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  have hexp : a = a - v + v := by omega
  rw [hu]
  conv_lhs => rw [hexp, pow_add]
  simp only [v]; push_cast; field_simp

/-- `p`-adic valuation lower bound on `evenBinomDiff (p ^ a) r` for odd prime `p` and
`1 ≤ r < p ^ a`: `p ^ (1 + a - v_p(r)) ∣ evenBinomDiff (p ^ a) r` (and in particular `p ^ 2 ∣`). -/
private lemma evenBinomDiff_dvd_prime {p a r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrq : r < p ^ a) :
    (p : ℤ) ^ (a - r.factorization p + 1) ∣ evenBinomDiff (p ^ a) r := by
  refine isPadicZeroMod_intCast_dvd ?_
  rw [evenBinomDiff_eq_prod (p ^ a) r hr1 (le_of_lt hrq)]
  have hsign : IsPadicZeroMod p 0 ((-1 : ℚ) ^ r) := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      isPadicZeroMod_of_int p ((-1 : ℤ) ^ r)
  have hqr : IsPadicZeroMod p (a - r.factorization p) (((p ^ a : ℕ) : ℚ) / (r : ℚ)) :=
    isPadicZeroMod_pow_div_exact hp r hr1 hrq
  have hdiff : IsPadicZeroMod p 1
      ((∏ j ∈ Finset.Icc 1 (r - 1), (1 + ((p ^ a : ℕ) : ℚ) / (j : ℚ))) -
        ∏ j ∈ Finset.Icc 1 (r - 1), (1 - ((p ^ a : ℕ) : ℚ) / (j : ℚ))) :=
    prod_add_sub_prod_sub_padic _ _ fun j hj => by
      rw [Finset.mem_Icc] at hj
      exact isPadicZeroMod_q_div_nat hp j hj.1 (by omega)
  have h1 : IsPadicZeroMod p (a - r.factorization p)
      ((-1 : ℚ) ^ r * (((p ^ a : ℕ) : ℚ) / (r : ℚ))) := by
    simpa only [zero_add] using isPadicZeroMod_mul hsign hqr
  exact isPadicZeroMod_mul h1 hdiff

/-- Sharpened `2`-adic valuation bound on `evenBinomDiff (2 ^ (2 * b)) r` for `b ≥ 1` and
`2 ≤ r < 3 * 2 ^ (2 * b - 2)` (which includes all `2 ≤ r ≤ 2 * M` when `3 * M + 1 = 2 ^ (2 * b)`):
* if `r ≤ 2 ^ (2 * b - 1)`, then `2 ^ (2 * b - v_2(r) + 3) ∣ c_r` (hence `2 ^ 4 ∣ c_r`);
* if `2 ^ (2 * b - 1) < r`, then `v_2(r) ≤ 2 * b - 3` and `2 ^ (2 * b - v_2(r) + 2) ∣ c_r`
  (hence `2 ^ 5 ∣ c_r`). -/
private lemma evenBinomDiff_dvd_two {b r : ℕ} (hb : 1 ≤ b) (hr1 : 1 ≤ r)
    (hr_hi : 4 * r < 3 * 2 ^ (2 * b)) :
    (r ≤ 2 ^ (2 * b - 1) →
      (2 : ℤ) ^ (2 * b - r.factorization 2 + 3) ∣ evenBinomDiff (2 ^ (2 * b)) r) ∧
    (2 ^ (2 * b - 1) < r → r.factorization 2 + 3 ≤ 2 * b ∧
      (2 : ℤ) ^ (2 * b - r.factorization 2 + 2) ∣ evenBinomDiff (2 ^ (2 * b)) r) := by
  set q : ℕ := 2 ^ (2 * b)
  set half : ℕ := 2 ^ (2 * b - 1)
  have hq_eq : q = 2 * half := by
    simp only [q, half]
    conv_lhs => rw [show 2 * b = 1 + (2 * b - 1) by omega, pow_add, pow_one]
  have hrq : r < q := by omega
  have hlt_half : ∀ j : ℕ, 1 ≤ j → j < half →
      IsPadicZeroMod 2 2 (((q : ℕ) : ℚ) / (j : ℚ)) := by
    intro j hj1 hjh
    have h := isPadicZeroMod_pow_div_exact Nat.prime_two j hj1 (by omega : j < 2 ^ (2 * b))
    have hv : j.factorization 2 < 2 * b - 1 := by
      by_contra hge
      push Not at hge
      have h1 : half ≤ 2 ^ j.factorization 2 := Nat.pow_le_pow_right (by omega) hge
      have h2 : 2 ^ j.factorization 2 ≤ j :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)
      omega
    exact isPadicZeroMod_mono (by omega) h
  have hgt_half : ∀ j : ℕ, half < j → j < q →
      IsPadicZeroMod 2 2 (((q : ℕ) : ℚ) / (j : ℚ)) := by
    intro j hjh hjq
    have h := isPadicZeroMod_pow_div_exact Nat.prime_two j (by omega) hjq
    have hv : j.factorization 2 < 2 * b - 1 := by
      by_contra hge
      push Not at hge
      have hdvd : half ∣ j := (Nat.pow_dvd_pow 2 hge).trans (Nat.ordProj_dvd j 2)
      rcases hdvd with ⟨m, hm⟩
      have : 0 < half := pow_pos (by omega) _
      have : 1 < m := by nlinarith
      have : m < 2 := by nlinarith
      omega
    exact isPadicZeroMod_mono (by omega) h
  have hsign : IsPadicZeroMod 2 0 ((-1 : ℚ) ^ r) := by
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      isPadicZeroMod_of_int 2 ((-1 : ℤ) ^ r)
  have hqr : IsPadicZeroMod 2 (2 * b - r.factorization 2) ((q : ℚ) / (r : ℚ)) :=
    isPadicZeroMod_pow_div_exact Nat.prime_two r hr1 hrq
  have hpref : IsPadicZeroMod 2 (2 * b - r.factorization 2)
      ((-1 : ℚ) ^ r * ((q : ℚ) / (r : ℚ))) := by
    simpa only [zero_add] using isPadicZeroMod_mul hsign hqr
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · refine isPadicZeroMod_intCast_dvd ?_
    rw [evenBinomDiff_eq_prod q r hr1 (le_of_lt hrq)]
    have hdiff := prod_add_sub_prod_sub_two (by omega : 1 ≤ 2) (Finset.Icc 1 (r - 1))
      (fun j => (q : ℚ) / (j : ℚ)) fun j hj => by
        rw [Finset.mem_Icc] at hj
        exact hlt_half j hj.1 (by omega)
    exact isPadicZeroMod_mul hpref hdiff
  · have hvr : r.factorization 2 + 3 ≤ 2 * b := by
      by_contra hge
      have hle : 2 * b - 2 ≤ r.factorization 2 := by omega
      have h2b : 2 ≤ 2 * b := by omega
      have hdvd : 2 ^ (2 * b - 2) ∣ r := (Nat.pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd r 2)
      rcases hdvd with ⟨m, rfl⟩
      have hhalf2 : half = 2 * 2 ^ (2 * b - 2) := by
        simp only [half]
        conv_lhs => rw [show 2 * b - 1 = 1 + (2 * b - 2) by omega, pow_add, pow_one]
      have hq4 : q = 4 * 2 ^ (2 * b - 2) := by rw [hq_eq, hhalf2]; ring
      have hpos : 0 < 2 ^ (2 * b - 2) := pow_pos (by omega) _
      have hmgt : 2 < m := by nlinarith
      have hmlt : m < 3 := by nlinarith
      omega
    refine ⟨hvr, isPadicZeroMod_intCast_dvd ?_⟩
    rw [evenBinomDiff_eq_prod q r hr1 (le_of_lt hrq)]
    set T : Finset ℕ := (Finset.Icc 1 (r - 1)).erase half
    have hmem : half ∈ Finset.Icc 1 (r - 1) := by
      rw [Finset.mem_Icc]
      have : 1 ≤ half := Nat.one_le_pow _ _ (by omega)
      omega
    have hp1 : (∏ j ∈ Finset.Icc 1 (r - 1), (1 + (q : ℚ) / (j : ℚ))) =
        3 * ∏ j ∈ T, (1 + (q : ℚ) / (j : ℚ)) := by
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      have hhq : (half : ℚ) ≠ 0 := by exact_mod_cast (by omega : half ≠ 0)
      rw [hq_eq]; push_cast; field_simp; norm_num
    have hp2 : (∏ j ∈ Finset.Icc 1 (r - 1), (1 - (q : ℚ) / (j : ℚ))) =
        (-1 : ℚ) * ∏ j ∈ T, (1 - (q : ℚ) / (j : ℚ)) := by
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      have hhq : (half : ℚ) ≠ 0 := by exact_mod_cast (by omega : half ≠ 0)
      rw [hq_eq]; push_cast; field_simp; norm_num
    rw [hp1, hp2]
    set P1 : ℚ := ∏ j ∈ T, (1 + (q : ℚ) / (j : ℚ))
    set P2 : ℚ := ∏ j ∈ T, (1 - (q : ℚ) / (j : ℚ))
    have hT2 : ∀ j ∈ T, IsPadicZeroMod 2 2 ((q : ℚ) / (j : ℚ)) := by
      intro j hj
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      rcases lt_or_gt_of_ne hj.1 with hlt | hgt'
      · exact hlt_half j hj.2.1 hlt
      · exact hgt_half j hgt' (by omega)
    have hdiffT : IsPadicZeroMod 2 3 (P1 - P2) :=
      prod_add_sub_prod_sub_two (by omega : 1 ≤ 2) T _ hT2
    have h4P2 : IsPadicZeroMod 2 2 (4 * P2) := by
      have hP2_0 : IsPadicZeroMod 2 0 P2 := isPadicZeroMod_prod_zero 2 T _ fun j hj =>
        isPadicZeroMod_sub (isPadicZeroMod_one 2) (isPadicZeroMod_mono (by omega) (hT2 j hj))
      simpa only [add_zero] using
        isPadicZeroMod_mul
          (by simpa only [Int.cast_ofNat] using isPadicZeroMod_intCast 2 2 4 ⟨1, by norm_num⟩)
          hP2_0
    have hcomb : IsPadicZeroMod 2 2 (3 * P1 - (-1 : ℚ) * P2) := by
      rw [show 3 * P1 - (-1 : ℚ) * P2 = 3 * (P1 - P2) + 4 * P2 by ring]
      refine isPadicZeroMod_add ?_ h4P2
      simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat 2 3)
        (isPadicZeroMod_mono (by omega : 2 ≤ 3) hdiffT)
    exact isPadicZeroMod_mul hpref hcomb

/-- Kummer carry valuation lower bound on central and shifted-central binomial coefficients. -/
private lemma kummer_dvd_centralBinom {p : ℕ} (hp : p.Prime) (n : ℕ) (S : Finset ℕ)
    (hcarry : ∀ i ∈ S, 1 ≤ i ∧ p ^ i ≤ 2 * (n % p ^ i)) :
    (p : ℤ) ^ S.card ∣ (Nat.choose (2 * n) n : ℤ) := by
  suffices hnat : p ^ S.card ∣ Nat.choose (2 * n) n by exact_mod_cast hnat
  have hne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [hp.pow_dvd_iff_le_factorization hne]
  set B : ℕ := max (Nat.log p (2 * n) + 1) (S.sup id + 1)
  have hB : Nat.log p (2 * n) < B := by omega
  have hfac := Nat.factorization_choose hp (by omega : n ≤ 2 * n) hB
  simp only [show 2 * n - n = n by omega, ← two_mul] at hfac
  rw [hfac]
  refine Finset.card_le_card fun i hi => ?_
  rcases hcarry i hi with ⟨hi1, hci⟩
  have hiB : i < B := by
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hiB⟩, hci⟩

/-- Kummer valuation for `n = (2 * p ^ a + 1) / 3` when `p ^ a ≡ 1 (mod 3)`:
* `p ≡ 1 (mod 3)`: `p ^ a ∣ C(2 * n, n)`;
* odd `p ≡ 2 (mod 3)`, `a = 2 * b`: `p ^ b ∣ C(2 * n, n)`;
* `p = 2`, `a = 2 * b`: `2 ^ (b + 1) ∣ C(2 * n, n)`. -/
private lemma centralBinom_dvd_p_mod3_eq1 {p a M : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    (hq : p ^ a = 3 * M + 1) :
    (p : ℤ) ^ a ∣ (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) := by
  have hpow_mod : ∀ k : ℕ, p ^ k % 3 = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp1]
  have h2 : 4 * M + 2 = 2 * (2 * M + 1) := by omega
  rw [h2]
  have hcard : (Finset.Icc 1 a).card = a := Nat.card_Icc 1 a |> fun _ => by
    simp only [Nat.card_Icc]; omega
  rw [← hcard]
  refine kummer_dvd_centralBinom hp (2 * M + 1) (Finset.Icc 1 a) fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  refine ⟨hi.1, ?_⟩
  have hpi1 : p ^ i % 3 = 1 := hpow_mod i
  have hpr1 : p ^ (a - i) % 3 = 1 := hpow_mod (a - i)
  set r : ℕ := (2 * p ^ i + 1) / 3
  have hr_eq : 3 * r = 2 * p ^ i + 1 := by omega
  have hpi_ge : 5 ≤ p ^ i := by
    have hp5 : 5 ≤ p := by
      have := hp.two_le; by_contra h; have : p ≤ 4 := by omega
      interval_cases p
      · omega
      · omega
      · exact not_prime_four hp
    exact le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hr_lt : r < p ^ i := by omega
  have h3n : 3 * (2 * M + 1) = 2 * p ^ a + 1 := by omega
  have hsplit : p ^ a = p ^ i * p ^ (a - i) := by rw [← pow_add, Nat.add_sub_of_le hi.2]
  set t : ℕ := (p ^ (a - i) - 1) / 3
  have ht_eq : p ^ (a - i) = 3 * t + 1 := by omega
  have hn_eq : 2 * M + 1 = 2 * t * p ^ i + r := by
    have : 3 * (2 * M + 1) = 3 * (2 * t * p ^ i + r) := by
      calc
        3 * (2 * M + 1) = 2 * (p ^ i * (3 * t + 1)) + 1 := by rw [h3n, hsplit, ht_eq]
        _ = 6 * t * p ^ i + (2 * p ^ i + 1) := by ring
        _ = 6 * t * p ^ i + 3 * r := by rw [hr_eq]
        _ = 3 * (2 * t * p ^ i + r) := by ring
    omega
  have hmod : (2 * M + 1) % p ^ i = r := by
    rw [hn_eq, mul_comm (2 * t) (p ^ i), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  rw [hmod]
  omega

private lemma p_even_pow_mod3 {p : ℕ} (hp2 : p % 3 = 2) (k : ℕ) : p ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_two, Nat.mul_mod, ih, Nat.mul_mod p p, hp2]

private lemma p_odd_pow_mod3 {p : ℕ} (hp2 : p % 3 = 2) (k : ℕ) : p ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, p_even_pow_mod3 hp2 k, hp2]

private lemma centralBinom_dvd_p_mod3_eq2_odd {p b M : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2)
    (hp_odd : p ≠ 2) (hq : p ^ (2 * b) = 3 * M + 1) :
    (p : ℤ) ^ b ∣ (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  rw [show 4 * M + 2 = 2 * (2 * M + 1) by omega]
  set S : Finset ℕ := (Finset.Icc 1 b).image (fun j => 2 * j)
  have hcard : S.card = b := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Nat.card_Icc]
    omega
  rw [← hcard]
  refine kummer_dvd_centralBinom hp (2 * M + 1) S fun i hi => ?_
  rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
  rw [Finset.mem_Icc] at hj
  refine ⟨by omega, ?_⟩
  have hpi1 : p ^ (2 * j) % 3 = 1 := p_even_pow_mod3 hp2 j
  have hpr1 : p ^ (2 * (b - j)) % 3 = 1 := p_even_pow_mod3 hp2 (b - j)
  set r : ℕ := (2 * p ^ (2 * j) + 1) / 3
  have hr_eq : 3 * r = 2 * p ^ (2 * j) + 1 := by omega
  have hpi_ge : 5 ≤ p ^ (2 * j) := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hr_lt : r < p ^ (2 * j) := by omega
  set t : ℕ := (p ^ (2 * (b - j)) - 1) / 3
  have ht_eq : p ^ (2 * (b - j)) = 3 * t + 1 := by omega
  have hsplit : p ^ (2 * b) = p ^ (2 * j) * p ^ (2 * (b - j)) := by
    rw [← pow_add, show 2 * j + 2 * (b - j) = 2 * b by omega]
  have hn_eq : 2 * M + 1 = 2 * t * p ^ (2 * j) + r := by
    have : 3 * (2 * M + 1) = 3 * (2 * t * p ^ (2 * j) + r) := by
      calc
        3 * (2 * M + 1) = 2 * p ^ (2 * b) + 1 := by omega
        _ = 2 * (p ^ (2 * j) * (3 * t + 1)) + 1 := by rw [hsplit, ht_eq]
        _ = 6 * t * p ^ (2 * j) + 3 * r := by linarith
        _ = 3 * (2 * t * p ^ (2 * j) + r) := by ring
    omega
  rw [hn_eq, mul_comm (2 * t), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  omega

private lemma centralBinom_dvd_two {b M : ℕ} (hq : 2 ^ (2 * b) = 3 * M + 1) :
    (2 : ℤ) ^ (b + 1) ∣ (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) := by
  rw [show 4 * M + 2 = 2 * (2 * M + 1) by omega]
  set S : Finset ℕ := insert 1 ((Finset.Icc 1 b).image (fun j => 2 * j))
  have h1nm : (1 : ℕ) ∉ (Finset.Icc 1 b).image (fun j => 2 * j) := by
    simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨j, _, h⟩; omega
  have hcard : S.card = b + 1 := by
    rw [Finset.card_insert_of_notMem h1nm,
      Finset.card_image_of_injective _ (fun x y h => by omega), Nat.card_Icc]
    omega
  rw [← hcard]
  refine kummer_dvd_centralBinom Nat.prime_two (2 * M + 1) S fun i hi => ?_
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · exact ⟨le_rfl, by omega⟩
  · rcases Finset.mem_image.mp hi' with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    refine ⟨by omega, ?_⟩
    have hpi1 : 2 ^ (2 * j) % 3 = 1 := p_even_pow_mod3 rfl j
    have hpr1 : 2 ^ (2 * (b - j)) % 3 = 1 := p_even_pow_mod3 rfl (b - j)
    set r : ℕ := (2 * 2 ^ (2 * j) + 1) / 3
    have hr_eq : 3 * r = 2 * 2 ^ (2 * j) + 1 := by omega
    have hpi_ge : 4 ≤ 2 ^ (2 * j) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hr_lt : r < 2 ^ (2 * j) := by omega
    have hpr_pos : 1 ≤ 2 ^ (2 * (b - j)) := Nat.one_le_pow _ _ (by omega)
    set t : ℕ := (2 ^ (2 * (b - j)) - 1) / 3
    have ht_eq : 2 ^ (2 * (b - j)) = 3 * t + 1 := by omega
    have hsplit : 2 ^ (2 * b) = 2 ^ (2 * j) * 2 ^ (2 * (b - j)) := by
      rw [← pow_add, show 2 * j + 2 * (b - j) = 2 * b by omega]
    have hn_eq : 2 * M + 1 = 2 * t * 2 ^ (2 * j) + r := by
      have : 3 * (2 * M + 1) = 3 * (2 * t * 2 ^ (2 * j) + r) := by
        calc
          3 * (2 * M + 1) = 2 * 2 ^ (2 * b) + 1 := by omega
          _ = 2 * (2 ^ (2 * j) * (3 * t + 1)) + 1 := by rw [hsplit, ht_eq]
          _ = 6 * t * 2 ^ (2 * j) + 3 * r := by linarith
          _ = 3 * (2 * t * 2 ^ (2 * j) + r) := by ring
      omega
    rw [hn_eq, mul_comm (2 * t), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    omega

/-- Unified Kummer carry valuation for shifted central binomials `C(2 * M_lo, M_lo + δ)` with
`p % 3 = 2` (both `p = 2` and odd `p ≥ 5`): if `3 * M_lo + 1 = c * p ^ m` (`c ∈ {1, 2}`),
`w ≤ m`, `p ^ w ∣ δ`, and `|δ| ≤ M_lo`, then `p ^ ((w + 1) / 2) ∣ C(2 * M_lo, (M_lo + δ).toNat)`
(every odd `i = 2 * j + 1 ≤ w` contributes a carry since `M_lo % p ^ i = (2 * p ^ i - 1) / 3`). -/
private lemma shifted_central_dvd_p_mod3_eq2 {p m M_lo w : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2)
    (hM : (3 * M_lo + 1) % p ^ m = 0) (hw : w ≤ m) (δ : ℤ)
    (hdvd : (p : ℤ) ^ w ∣ δ) (habs : δ.natAbs ≤ M_lo) :
    (p : ℤ) ^ ((w + 1) / 2) ∣ (Nat.choose (2 * M_lo) ((M_lo : ℤ) + δ).toNat : ℤ) := by
  set K : ℕ := ((M_lo : ℤ) + δ).toNat
  set L : ℕ := ((M_lo : ℤ) - δ).toNat
  have hKL : K + L = 2 * M_lo := by omega
  have hKle : K ≤ 2 * M_lo := by omega
  suffices hnat : p ^ ((w + 1) / 2) ∣ Nat.choose (2 * M_lo) K by exact_mod_cast hnat
  have hne : Nat.choose (2 * M_lo) K ≠ 0 := (Nat.choose_pos hKle).ne'
  rw [hp.pow_dvd_iff_le_factorization hne]
  set k : ℕ := (w + 1) / 2
  set S : Finset ℕ := (Finset.range k).image (fun j => 2 * j + 1)
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  set B : ℕ := max (Nat.log p (2 * M_lo) + 1) (2 * k + 2)
  have hfac := Nat.factorization_choose hp hKle (by omega : Nat.log p (2 * M_lo) < B)
  rw [show 2 * M_lo - K = L by omega] at hfac
  rw [hfac, ← hcard]
  refine Finset.card_le_card fun i hi => ?_
  rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  have hiw : 2 * j + 1 ≤ w := by omega
  have him : 2 * j + 1 ≤ m := le_trans hiw hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  set q : ℕ := p ^ (2 * j + 1)
  have hq2 : q % 3 = 2 := p_odd_pow_mod3 hp2 j
  have hq_ge : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  set r : ℕ := (2 * q - 1) / 3
  have hr_eq : 3 * r + 1 = 2 * q := by omega
  have hr_lt : r < q := by omega
  have hq_dvd_M : (q : ℤ) ∣ (3 * (M_lo : ℤ) + 1) := by
    have h1 : p ^ m ∣ 3 * M_lo + 1 := Nat.dvd_of_mod_eq_zero hM
    have h2 : q ∣ 3 * M_lo + 1 := (Nat.pow_dvd_pow p him).trans h1
    exact_mod_cast h2
  have hq_dvd_Mr : (q : ℤ) ∣ ((M_lo : ℤ) - (r : ℤ)) := by
    have h3 : (q : ℤ) ∣ 3 * ((M_lo : ℤ) - (r : ℤ)) := by
      have : 3 * ((M_lo : ℤ) - (r : ℤ)) = (3 * (M_lo : ℤ) + 1) - 2 * (q : ℤ) := by omega
      rw [this]
      exact dvd_sub hq_dvd_M ⟨2, by ring⟩
    have hcop : IsCoprime (q : ℤ) 3 := by
      have hc : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun hd => by
        have := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp hd; omega
      exact (Nat.isCoprime_iff_coprime.mpr hc).pow_left
    exact hcop.dvd_of_dvd_mul_left h3
  have hq_dvd_d : (q : ℤ) ∣ δ := (pow_dvd_pow (p : ℤ) hiw).trans hdvd
  have hKmod : K % q = r := by
    have hd : (q : ℤ) ∣ ((K : ℤ) - (r : ℤ)) := by
      have : (K : ℤ) - (r : ℤ) = ((M_lo : ℤ) - (r : ℤ)) + δ := by omega
      rw [this]; exact dvd_add hq_dvd_Mr hq_dvd_d
    have hmodz : (K : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd hd)
    have hmodn : K % q = r % q := by exact_mod_cast hmodz
    rw [hmodn, Nat.mod_eq_of_lt hr_lt]
  have hLmod : L % q = r := by
    have hd : (q : ℤ) ∣ ((L : ℤ) - (r : ℤ)) := by
      have : (L : ℤ) - (r : ℤ) = ((M_lo : ℤ) - (r : ℤ)) - δ := by omega
      rw [this]; exact dvd_sub hq_dvd_Mr hq_dvd_d
    have hmodz : (L : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd hd)
    have hmodn : L % q = r % q := by exact_mod_cast hmodz
    rw [hmodn, Nat.mod_eq_of_lt hr_lt]
  rw [hKmod, hLmod]
  omega

/-- Extended binomial coefficient `extChoose M z = C(M, z)` for `z ≥ 0` and `0` for `z < 0`. -/
private def extChoose (M : ℕ) (z : ℤ) : ℤ :=
  if 0 ≤ z then (Nat.choose M z.toNat : ℤ) else 0

private lemma extChoose_of_neg (M : ℕ) {z : ℤ} (hz : z < 0) : extChoose M z = 0 :=
  if_neg (not_le_of_gt hz)

private lemma extChoose_of_gt (M : ℕ) {z : ℤ} (hz : (M : ℤ) < z) : extChoose M z = 0 := by
  unfold extChoose
  split_ifs with h
  · simp only [Nat.choose_eq_zero_of_lt (by omega : M < z.toNat), Nat.cast_zero]
  · rfl

private lemma extChoose_natCast (M k : ℕ) : extChoose M (k : ℤ) = (Nat.choose M k : ℤ) := by
  simp only [extChoose, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

private lemma extChoose_add (A B : ℕ) (z : ℤ) :
    extChoose (A + B) z =
      ∑ j ∈ Finset.Icc (0 : ℤ) (B : ℤ), extChoose A (z - j) * extChoose B j := by
  have hbij : (∑ j ∈ Finset.Icc (0 : ℤ) (B : ℤ), extChoose A (z - j) * extChoose B j) =
      ∑ k ∈ Finset.range (B + 1), extChoose A (z - (k : ℤ)) * (Nat.choose B k : ℤ) := by
    refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k1 _ k2 _ h; exact Int.ofNat.inj h
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj.1⟩
    · intro k _; rw [extChoose_natCast]
  rw [hbij]
  by_cases hz : 0 ≤ z
  · set n : ℕ := z.toNat
    have hzn : z = (n : ℤ) := (Int.toNat_of_nonneg hz).symm
    rw [hzn, extChoose_natCast]
    have hv := Nat.add_choose_eq B A n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Nat.choose B i * Nat.choose A j) n,
      add_comm B A] at hv
    have hvz : (Nat.choose (A + B) n : ℤ) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose A (n - k) : ℤ) * (Nat.choose B k : ℤ) := by
      rw [hv]; push_cast; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hvz]
    set N : ℕ := max n B + 1
    have hs1 : (∑ k ∈ Finset.range (n + 1), (Nat.choose A (n - k) : ℤ) * (Nat.choose B k : ℤ)) =
        ∑ k ∈ Finset.range N, extChoose A ((n : ℤ) - (k : ℤ)) * (Nat.choose B k : ℤ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, extChoose_natCast]
      · intro k _ hnk
        rw [Finset.mem_range] at hnk
        rw [extChoose_of_neg A (by omega), zero_mul]
    have hs2 : (∑ k ∈ Finset.range (B + 1),
        extChoose A ((n : ℤ) - (k : ℤ)) * (Nat.choose B k : ℤ)) =
        ∑ k ∈ Finset.range N, extChoose A ((n : ℤ) - (k : ℤ)) * (Nat.choose B k : ℤ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : B + 1 ≤ N))]
      intro k _ hnk
      rw [Finset.mem_range] at hnk
      rw [Nat.choose_eq_zero_of_lt (by omega : B < k), Nat.cast_zero, mul_zero]
    rw [hs1, hs2]
  · rw [extChoose_of_neg _ (by omega)]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [extChoose_of_neg A (by omega), zero_mul]

/-- Full shifted-product sum `∑_{j = lo}^{hi} extChoose B j * extChoose B (j - δ) = C(2*B, B + δ)`
whenever `[lo, hi]` covers `[max(0, δ), min(B, B + δ)]` and `|δ| ≤ B` (and `0` if `|δ| > B`). -/
private lemma extChoose_shifted_vandermonde (B : ℕ) (δ lo hi : ℤ)
    (hlo : lo ≤ max 0 δ) (hhi : min (B : ℤ) ((B : ℤ) + δ) ≤ hi) :
    (∑ j ∈ Finset.Icc lo hi, extChoose B j * extChoose B (j - δ)) =
      if δ.natAbs ≤ B then (Nat.choose (2 * B) ((B : ℤ) + δ).toNat : ℤ) else 0 := by
  by_cases habs : δ.natAbs ≤ B
  · rw [if_pos habs]
    have hsub_eq : (∑ j ∈ Finset.Icc lo hi, extChoose B j * extChoose B (j - δ)) =
        ∑ j ∈ Finset.Icc (max 0 δ) (min (B : ℤ) ((B : ℤ) + δ)),
          extChoose B j * extChoose B (j - δ) := by
      symm
      refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) ?_
      intro j _ hnj
      rw [Finset.mem_Icc] at hnj
      by_cases hj0 : j < 0
      · rw [extChoose_of_neg B hj0, zero_mul]
      · by_cases hjd : j - δ < 0
        · rw [extChoose_of_neg B hjd, mul_zero]
        · by_cases hjB : (B : ℤ) < j
          · rw [extChoose_of_gt B hjB, zero_mul]
          · have hjdB : (B : ℤ) < j - δ := by omega
            rw [extChoose_of_gt B hjdB, mul_zero]
    rw [hsub_eq]
    have hadd := extChoose_add B B ((B : ℤ) + δ)
    rw [show B + B = 2 * B by omega,
      show (B : ℤ) + δ = ((((B : ℤ) + δ).toNat : ℕ) : ℤ) by omega,
      extChoose_natCast] at hadd
    rw [hadd]
    have hsub2 : (∑ j ∈ Finset.Icc (max 0 δ) (min (B : ℤ) ((B : ℤ) + δ)),
        extChoose B j * extChoose B (j - δ)) =
        ∑ j ∈ Finset.Icc (0 : ℤ) (B : ℤ), extChoose B j * extChoose B (j - δ) := by
      refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) ?_
      intro j hj hnj
      rw [Finset.mem_Icc] at hj hnj
      by_cases hjd : j - δ < 0
      · rw [extChoose_of_neg B hjd, mul_zero]
      · rw [extChoose_of_gt B (by omega : (B : ℤ) < j - δ), mul_zero]
    rw [hsub2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsym2 : extChoose B (j - δ) = extChoose B ((B : ℤ) - (j - δ)) := by
      by_cases h1 : j - δ < 0
      · rw [extChoose_of_neg B h1, extChoose_of_gt B (by omega)]
      · by_cases h2 : (B : ℤ) < j - δ
        · rw [extChoose_of_gt B h2, extChoose_of_neg B (by omega)]
        · set t : ℕ := (j - δ).toNat
          rw [show j - δ = (t : ℤ) by omega,
            show (B : ℤ) - (t : ℤ) = ((B - t : ℕ) : ℤ) by omega,
            extChoose_natCast, extChoose_natCast, Nat.choose_symm (by omega : t ≤ B)]
    rw [hsym2, mul_comm]
    congr 2
    omega
  · rw [if_neg habs]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj0 : j < 0
    · rw [extChoose_of_neg B hj0, zero_mul]
    · by_cases hjB : (B : ℤ) < j
      · rw [extChoose_of_gt B hjB, zero_mul]
      · by_cases hjd : j - δ < 0
        · rw [extChoose_of_neg B hjd, mul_zero]
        · rw [extChoose_of_gt B (by omega : (B : ℤ) < j - δ), mul_zero]

/-- Absorption divisibility: if `0 < |h| < p ^ m`, then
`p ^ (m - v_p(|h|)) ∣ extChoose (M_hi * p ^ m) (A * p ^ m + h)`. -/
private lemma extChoose_mul_pow_dvd {p m : ℕ} (hp : p.Prime) (M_hi : ℕ) (A h : ℤ)
    (hh0 : h ≠ 0) (hh_lt : h.natAbs < p ^ m) :
    (p : ℤ) ^ (m - h.natAbs.factorization p) ∣
      extChoose (M_hi * p ^ m) (A * (p : ℤ) ^ m + h) := by
  set z : ℤ := A * (p : ℤ) ^ m + h
  by_cases hz : z ≤ 0
  · rcases lt_or_eq_of_le hz with hlt | heq
    · rw [extChoose_of_neg _ hlt]; exact dvd_zero _
    · exfalso
      have hdvd : (p : ℤ) ^ m ∣ h := ⟨-A, by linarith⟩
      have hnd : p ^ m ∣ h.natAbs := Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using hdvd)
      have hle : p ^ m ≤ h.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hh0) hnd
      omega
  · push Not at hz
    set K : ℕ := z.toNat
    have hKz : (K : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz)
    have hKpos : 1 ≤ K := by omega
    rw [show z = (K : ℤ) from hKz.symm, extChoose_natCast]
    set N : ℕ := M_hi * p ^ m
    by_cases hC0 : Nat.choose N K = 0
    · rw [hC0, Nat.cast_zero]; exact dvd_zero _
    suffices hnat : p ^ (m - h.natAbs.factorization p) ∣ Nat.choose N K by exact_mod_cast hnat
    set v : ℕ := h.natAbs.factorization p
    have hvm : v < m := by
      by_contra hge; push Not at hge
      have h1 : p ^ m ≤ p ^ v := Nat.pow_le_pow_right hp.pos hge
      have h2 : p ^ v ≤ h.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hh0) (Nat.ordProj_dvd h.natAbs p)
      omega
    have hKv : K.factorization p = v := by
      have hdiff : (p : ℤ) ^ m ∣ ((K : ℤ) - h) := ⟨A, by rw [hKz]; simp only [z]; ring⟩
      have hpv_h : (p : ℤ) ^ v ∣ h :=
        (Int.natCast_dvd.mpr (Nat.ordProj_dvd h.natAbs p)) |> fun hd => by
          simpa only [Nat.cast_pow] using hd
      have hpv_K : p ^ v ∣ K := by
        have hz1 : (p : ℤ) ^ v ∣ (K : ℤ) := by
          rw [show (K : ℤ) = ((K : ℤ) - h) + h by ring]
          exact dvd_add ((pow_dvd_pow (p : ℤ) (le_of_lt hvm)).trans hdiff) hpv_h
        exact_mod_cast hz1
      have hnpv1_K : ¬ p ^ (v + 1) ∣ K := by
        intro hc
        have hcz : (p : ℤ) ^ (v + 1) ∣ (K : ℤ) := by exact_mod_cast hc
        have hhz : (p : ℤ) ^ (v + 1) ∣ h := by
          rw [show h = (K : ℤ) - ((K : ℤ) - h) by ring]
          exact dvd_sub hcz ((pow_dvd_pow (p : ℤ) hvm).trans hdiff)
        have hhn : p ^ (v + 1) ∣ h.natAbs :=
          Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using hhz)
        have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hh0)).mp hhn
        omega
      have hge := (hp.pow_dvd_iff_le_factorization (by omega : K ≠ 0)).mp hpv_K
      have hlt : ¬ v + 1 ≤ K.factorization p :=
        fun hle => hnpv1_K ((hp.pow_dvd_iff_le_factorization (by omega : K ≠ 0)).mpr hle)
      omega
    have hNpos : 1 ≤ N := by
      by_contra h0; have hN0 : N = 0 := by omega
      rw [hN0, Nat.choose_eq_zero_of_lt (by omega : 0 < K)] at hC0; exact hC0 rfl
    have habs_eq : K * Nat.choose N K = N * Nat.choose (N - 1) (K - 1) := by
      have := Nat.add_one_mul_choose_eq (N - 1) (K - 1)
      rw [show N - 1 + 1 = N by omega, show K - 1 + 1 = K by omega] at this
      linarith
    have hpm_dvd : p ^ m ∣ K * Nat.choose N K := by
      rw [habs_eq]; exact ⟨M_hi * Nat.choose (N - 1) (K - 1), by simp only [N]; ring⟩
    have hfac_ge := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by omega) hC0)).mp hpm_dvd
    rw [Nat.factorization_mul (by omega) hC0, Finsupp.add_apply, hKv] at hfac_ge
    exact (hp.pow_dvd_iff_le_factorization hC0).mpr (by omega)

/-- Decomposition of a block sum `∑_{u = 0}^top extChoose (M_hi * q + M_lo) (A * q + u) *
extChoose (M_hi * q + M_lo) (B * q + u)` by `extChoose_add` and the change of variables
`h_1 = u - j_1`, `h_2 = u - j_2`. -/
private lemma block_sum_expand (q M_hi M_lo top : ℕ) (A B : ℤ) :
    (∑ u ∈ Finset.Icc (0 : ℤ) (top : ℤ),
      extChoose (M_hi * q + M_lo) (A * (q : ℤ) + u) *
        extChoose (M_hi * q + M_lo) (B * (q : ℤ) + u)) =
    ∑ h1 ∈ Finset.Icc (-(M_lo : ℤ)) (top : ℤ),
      ∑ h2 ∈ Finset.Icc (-(M_lo : ℤ)) (top : ℤ),
        extChoose (M_hi * q) (A * (q : ℤ) + h1) *
          extChoose (M_hi * q) (B * (q : ℤ) + h2) *
          ∑ j ∈ Finset.Icc (max 0 (-h1)) ((top : ℤ) - h1),
            extChoose M_lo j * extChoose M_lo (j - (h2 - h1)) := by
  have hexp : ∀ u ∈ Finset.Icc (0 : ℤ) (top : ℤ),
      extChoose (M_hi * q + M_lo) (A * (q : ℤ) + u) *
        extChoose (M_hi * q + M_lo) (B * (q : ℤ) + u) =
      ∑ h1 ∈ Finset.Icc (-(M_lo : ℤ)) (top : ℤ),
        ∑ h2 ∈ Finset.Icc (-(M_lo : ℤ)) (top : ℤ),
          extChoose (M_hi * q) (A * (q : ℤ) + h1) *
            extChoose (M_hi * q) (B * (q : ℤ) + h2) *
            (extChoose M_lo (u - h1) * extChoose M_lo (u - h2)) := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hfactor : ∀ C : ℤ, extChoose (M_hi * q + M_lo) (C * (q : ℤ) + u) =
        ∑ h ∈ Finset.Icc (-(M_lo : ℤ)) (top : ℤ),
          extChoose (M_hi * q) (C * (q : ℤ) + h) * extChoose M_lo (u - h) := by
      intro C
      rw [extChoose_add (M_hi * q) M_lo (C * (q : ℤ) + u)]
      have hbij : (∑ j ∈ Finset.Icc (0 : ℤ) (M_lo : ℤ),
          extChoose (M_hi * q) (C * (q : ℤ) + u - j) * extChoose M_lo j) =
          ∑ h ∈ Finset.Icc (u - (M_lo : ℤ)) u,
            extChoose (M_hi * q) (C * (q : ℤ) + h) * extChoose M_lo (u - h) := by
        refine Finset.sum_bij (fun j _ => u - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 _ j2 _ h; omega
        · intro h hh; rw [Finset.mem_Icc] at hh
          exact ⟨u - h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rw [show C * (q : ℤ) + (u - j) = C * (q : ℤ) + u - j by ring,
            show u - (u - j) = j by ring]
      rw [hbij]
      refine Finset.sum_subset (fun h hh => by rw [Finset.mem_Icc] at hh ⊢; omega) ?_
      intro h _ hnh
      rw [Finset.mem_Icc] at hnh
      by_cases hlt : u < h
      · rw [extChoose_of_neg M_lo (by omega), mul_zero]
      · rw [extChoose_of_gt M_lo (by omega), mul_zero]
    rw [hfactor A, hfactor B, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h2 _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h2 _ => ?_
  rw [Finset.mul_sum]
  have hshift : (∑ u ∈ Finset.Icc (0 : ℤ) (top : ℤ),
      extChoose (M_hi * q) (A * (q : ℤ) + h1) * extChoose (M_hi * q) (B * (q : ℤ) + h2) *
        (extChoose M_lo (u - h1) * extChoose M_lo (u - h2))) =
      ∑ j ∈ Finset.Icc (-h1) ((top : ℤ) - h1),
        extChoose (M_hi * q) (A * (q : ℤ) + h1) * extChoose (M_hi * q) (B * (q : ℤ) + h2) *
          (extChoose M_lo j * extChoose M_lo (j - (h2 - h1))) := by
    refine Finset.sum_bij (fun u _ => u - h1) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u1 _ u2 _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j + h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro u _; rw [show u - h1 - (h2 - h1) = u - h2 by ring]
  rw [hshift]
  symm
  refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) ?_
  intro j hj hnj
  rw [Finset.mem_Icc] at hj hnj
  rw [extChoose_of_neg M_lo (by omega : j < 0), zero_mul, mul_zero]

/-- Tile an integer interval `[Q0 * q, Q1 * q + rem]` (`0 < q`, `0 ≤ rem < q`) into full
`q`-blocks `[Q * q, Q * q + (q - 1)]` plus one top block `[Q1 * q, Q1 * q + rem]`. -/
private lemma interval_block_dvd {q rem : ℕ} (hq : 0 < q) (hrem : rem < q)
    (d : ℤ) (g : ℤ → ℤ)
    (hfull : ∀ Q : ℤ, d ∣ ∑ u ∈ Finset.Icc (0 : ℤ) ((q : ℤ) - 1), g (Q * (q : ℤ) + u))
    (htop : ∀ Q : ℤ, d ∣ ∑ u ∈ Finset.Icc (0 : ℤ) (rem : ℤ), g (Q * (q : ℤ) + u))
    (lo hi : ℤ) (hlo : (q : ℤ) ∣ lo) (hhi : hi % (q : ℤ) = (rem : ℤ)) :
    d ∣ ∑ j ∈ Finset.Icc lo hi, g j := by
  by_cases hle : lo ≤ hi
  · rcases hlo with ⟨Q0, rfl⟩
    rw [mul_comm (q : ℤ) Q0]
    set Q1 : ℤ := hi / (q : ℤ)
    have hhi_eq : hi = Q1 * (q : ℤ) + (rem : ℤ) := by
      have := Int.mul_ediv_add_emod hi (q : ℤ)
      rw [hhi, mul_comm (q : ℤ) Q1] at this
      exact this.symm
    have hQle : Q0 ≤ Q1 := by
      by_contra hgt
      have h1 : Q1 + 1 ≤ Q0 := by omega
      have h2 : (Q1 + 1) * (q : ℤ) ≤ Q0 * (q : ℤ) := mul_le_mul_of_nonneg_right h1 (by omega)
      linarith
    obtain ⟨n, hQ1⟩ : ∃ n : ℕ, Q1 = Q0 + (n : ℤ) := ⟨(Q1 - Q0).toNat, by omega⟩
    rw [hhi_eq, hQ1]
    clear hhi_eq hQ1 hQle hle hhi Q1
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hbij : (∑ j ∈ Finset.Icc (Q0 * (q : ℤ)) (Q0 * (q : ℤ) + (rem : ℤ)), g j) =
          ∑ u ∈ Finset.Icc (0 : ℤ) (rem : ℤ), g (Q0 * (q : ℤ) + u) := by
        refine Finset.sum_bij (fun j _ => j - Q0 * (q : ℤ)) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 _ j2 _ h; omega
        · intro u hu; rw [Finset.mem_Icc] at hu
          exact ⟨Q0 * (q : ℤ) + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rw [show Q0 * (q : ℤ) + (j - Q0 * (q : ℤ)) = j by ring]
      rw [hbij]
      exact htop Q0
    | succ k ih =>
      set mid : ℤ := (Q0 + (k : ℤ) + 1) * (q : ℤ)
      have hunion : Finset.Icc (Q0 * (q : ℤ)) ((Q0 + ((k + 1 : ℕ) : ℤ)) * (q : ℤ) + (rem : ℤ)) =
          Finset.Icc (Q0 * (q : ℤ)) ((Q0 + (k : ℤ)) * (q : ℤ) + ((q : ℤ) - 1)) ∪
            Finset.Icc mid (mid + (rem : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, mid]; push_cast; constructor
        · intro hj
          by_cases hjm : j < (Q0 + (k : ℤ) + 1) * (q : ℤ)
          · left; exact ⟨hj.1, by linarith⟩
          · right; exact ⟨by linarith, by linarith⟩
        · rintro (hj | hj) <;> constructor <;> nlinarith
      have hdisj : Disjoint
          (Finset.Icc (Q0 * (q : ℤ)) ((Q0 + (k : ℤ)) * (q : ℤ) + ((q : ℤ) - 1)))
          (Finset.Icc mid (mid + (rem : ℤ))) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          simp only [Finset.mem_Icc, mid] at h1 h2; linarith
      rw [hunion, Finset.sum_union hdisj]
      refine dvd_add ?_ ?_
      · -- Split `[Q0*q, (Q0+k)*q + q-1]` into `k` steps by induction on `k`!
        clear ih hunion hdisj mid
        induction k with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          have hbij : (∑ j ∈ Finset.Icc (Q0 * (q : ℤ)) (Q0 * (q : ℤ) + ((q : ℤ) - 1)), g j) =
              ∑ u ∈ Finset.Icc (0 : ℤ) ((q : ℤ) - 1), g (Q0 * (q : ℤ) + u) := by
            refine Finset.sum_bij (fun j _ => j - Q0 * (q : ℤ)) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
            · intro j1 _ j2 _ h; omega
            · intro u hu; rw [Finset.mem_Icc] at hu
              exact ⟨Q0 * (q : ℤ) + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j _; rw [show Q0 * (q : ℤ) + (j - Q0 * (q : ℤ)) = j by ring]
          rw [hbij]; exact hfull Q0
        | succ t iht =>
          set m2 : ℤ := (Q0 + (t : ℤ) + 1) * (q : ℤ)
          have hu2 : Finset.Icc (Q0 * (q : ℤ))
              ((Q0 + ((t + 1 : ℕ) : ℤ)) * (q : ℤ) + ((q : ℤ) - 1)) =
              Finset.Icc (Q0 * (q : ℤ)) ((Q0 + (t : ℤ)) * (q : ℤ) + ((q : ℤ) - 1)) ∪
                Finset.Icc m2 (m2 + ((q : ℤ) - 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union, m2]; push_cast; constructor
            · intro hj
              by_cases hjm : j < (Q0 + (t : ℤ) + 1) * (q : ℤ)
              · left; exact ⟨hj.1, by linarith⟩
              · right; exact ⟨by linarith, by linarith⟩
            · rintro (hj | hj) <;> constructor <;> nlinarith
          have hd2 : Disjoint
              (Finset.Icc (Q0 * (q : ℤ)) ((Q0 + (t : ℤ)) * (q : ℤ) + ((q : ℤ) - 1)))
              (Finset.Icc m2 (m2 + ((q : ℤ) - 1))) :=
            Finset.disjoint_left.mpr fun j h1 h2 => by
              simp only [Finset.mem_Icc, m2] at h1 h2; linarith
          rw [hu2, Finset.sum_union hd2]
          refine dvd_add iht ?_
          have hbij : (∑ j ∈ Finset.Icc m2 (m2 + ((q : ℤ) - 1)), g j) =
              ∑ u ∈ Finset.Icc (0 : ℤ) ((q : ℤ) - 1), g ((Q0 + (t : ℤ) + 1) * (q : ℤ) + u) := by
            refine Finset.sum_bij (fun j _ => j - m2) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
            · intro j1 _ j2 _ h; omega
            · intro u hu; rw [Finset.mem_Icc] at hu
              exact ⟨m2 + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j _; simp only [m2]; ring_nf
          rw [hbij]; exact hfull (Q0 + (t : ℤ) + 1)
      · have hbij : (∑ j ∈ Finset.Icc mid (mid + (rem : ℤ)), g j) =
            ∑ u ∈ Finset.Icc (0 : ℤ) (rem : ℤ), g ((Q0 + (k : ℤ) + 1) * (q : ℤ) + u) := by
          refine Finset.sum_bij (fun j _ => j - mid) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j1 _ j2 _ h; omega
          · intro u hu; rw [Finset.mem_Icc] at hu
            exact ⟨mid + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; simp only [mid]; ring_nf
        rw [hbij]; exact htop (Q0 + (k : ℤ) + 1)
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; exact dvd_zero d

/-- Zero-cancellation Vandermonde block lemma for odd prime `p ≡ 2 (mod 3)`: for every `l : ℕ`,
setting `m = 2 * l + 1` and `q = p ^ m`, if `3 * (M % q) + 1 = 2 * q`, then for all `A, B : ℤ`,
both the full block (`0 ≤ u ≤ q - 1`) and the top block (`0 ≤ u ≤ (q - 2) / 3`) of
`extChoose M (A * q + u) * extChoose M (B * q + u)` are divisible by `p ^ (l + 1)`. -/
private lemma vandermonde_block_dvd_odd {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) (hp_odd : p ≠ 2) :
    ∀ (l M : ℕ), 3 * (M % p ^ (2 * l + 1)) + 1 = 2 * p ^ (2 * l + 1) →
      (∀ A B : ℤ, (p : ℤ) ^ (l + 1) ∣
        ∑ u ∈ Finset.Icc (0 : ℤ) ((p ^ (2 * l + 1) : ℕ) - 1 : ℤ),
          extChoose M (A * (p : ℤ) ^ (2 * l + 1) + u) *
            extChoose M (B * (p : ℤ) ^ (2 * l + 1) + u)) ∧
      (∀ A B : ℤ, (p : ℤ) ^ (l + 1) ∣
        ∑ u ∈ Finset.Icc (0 : ℤ) (((p ^ (2 * l + 1) - 2) / 3 : ℕ) : ℤ),
          extChoose M (A * (p : ℤ) ^ (2 * l + 1) + u) *
            extChoose M (B * (p : ℤ) ^ (2 * l + 1) + u)) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro M hMmod
    set m : ℕ := 2 * l + 1
    set q : ℕ := p ^ m
    have hq_ge : 5 ≤ q := le_trans hp5 (Nat.le_self_pow (by omega) p)
    have hq2 : q % 3 = 2 := p_odd_pow_mod3 hp2 l
    set M_lo : ℕ := M % q
    set M_hi : ℕ := M / q
    have hM_eq : M = M_hi * q + M_lo := by rw [mul_comm, Nat.div_add_mod]
    have hMlo_eq : 3 * M_lo + 1 = 2 * q := hMmod
    have hcentral : (p : ℤ) ^ (l + 1) ∣ (Nat.choose (2 * M_lo) M_lo : ℤ) := by
      have hc := shifted_central_dvd_p_mod3_eq2 (p := p) (m := m) (M_lo := M_lo) (w := m)
        hp hp2 (by rw [hMlo_eq, Nat.mul_mod_left]) le_rfl 0 (dvd_zero _) (by simp only [
          Int.natAbs_zero, Nat.zero_le])
      simpa only [show (m + 1) / 2 = l + 1 by omega, add_zero, Int.toNat_natCast] using hc
    have hmode : ∀ (isTop : Bool) (A B : ℤ),
        let top : ℕ := if isTop then (q - 2) / 3 else q - 1
        (p : ℤ) ^ (l + 1) ∣
          ∑ u ∈ Finset.Icc (0 : ℤ) (top : ℤ),
            extChoose M (A * (q : ℤ) + u) * extChoose M (B * (q : ℤ) + u) := by
      intro isTop A B top
      have htop_lt : top < q := by simp only [top]; split_ifs <;> omega
      rw [hM_eq, block_sum_expand q M_hi M_lo top A B]
      refine Finset.dvd_sum fun h1 hh1 => Finset.dvd_sum fun h2 hh2 => ?_
      rw [Finset.mem_Icc] at hh1 hh2
      have h1_lt : h1.natAbs < q := by omega
      have h2_lt : h2.natAbs < q := by omega
      by_cases h12_zero : h1 = 0 ∧ h2 = 0
      · rcases h12_zero with ⟨rfl, rfl⟩
        simp only [neg_zero, max_self, sub_zero]
        refine dvd_mul_of_dvd_right ?_ _
        cases isTop
        · have hv := extChoose_shifted_vandermonde M_lo 0 0 (top : ℤ) (by omega)
            (by simp only [top, Bool.false_eq_true, ↓reduceIte]; omega)
          simp only [sub_zero, Int.natAbs_zero, Nat.zero_le, ↓reduceIte, add_zero,
            Int.toNat_natCast] at hv
          rw [hv]; exact hcentral
        · simp only [top, ↓reduceIte]
          set t : ℕ := (q - 2) / 3
          have hMlo_t : M_lo = 2 * t + 1 := by omega
          have hsum_nat : (∑ j ∈ Finset.Icc (0 : ℤ) (t : ℤ), extChoose M_lo j * extChoose M_lo j) =
              ∑ k ∈ Finset.range (t + 1), (Nat.choose (2 * t + 1) k : ℤ) ^ 2 := by
            rw [hMlo_t]
            refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_).symm
            · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
            · intro k1 _ k2 _ h; exact Int.ofNat.inj h
            · intro j hj; rw [Finset.mem_Icc] at hj
              exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj.1⟩
            · intro k _; rw [extChoose_natCast, sq]
          have h2sum : 2 * (∑ j ∈ Finset.Icc (0 : ℤ) (t : ℤ),
              extChoose M_lo j * extChoose M_lo j) = (Nat.choose (2 * M_lo) M_lo : ℤ) := by
            rw [hsum_nat, half_sum_choose_sq_odd t, hMlo_t,
              show 2 * (2 * t + 1) = 4 * t + 2 by omega]
          have hcop2 : IsCoprime ((p : ℤ) ^ (l + 1)) 2 :=
            (coprime_prime_of_ge5 hp hp5).1.pow_left
          exact hcop2.dvd_of_dvd_mul_left (h2sum ▸ hcentral)
      · set v1 : ℕ := if h1 = 0 then 0 else m - h1.natAbs.factorization p
        set v2 : ℕ := if h2 = 0 then 0 else m - h2.natAbs.factorization p
        have hd1 : (p : ℤ) ^ v1 ∣ extChoose (M_hi * q) (A * (q : ℤ) + h1) := by
          by_cases h10 : h1 = 0
          · simp only [v1, if_pos h10, pow_zero]; exact one_dvd _
          · simp only [v1, if_neg h10]
            simpa only [q, Nat.cast_pow] using extChoose_mul_pow_dvd hp M_hi A h1 h10 h1_lt
        have hd2 : (p : ℤ) ^ v2 ∣ extChoose (M_hi * q) (B * (q : ℤ) + h2) := by
          by_cases h20 : h2 = 0
          · simp only [v2, if_pos h20, pow_zero]; exact one_dvd _
          · simp only [v2, if_neg h20]
            simpa only [q, Nat.cast_pow] using extChoose_mul_pow_dvd hp M_hi B h2 h20 h2_lt
        have hd12 : (p : ℤ) ^ (v1 + v2) ∣
            extChoose (M_hi * q) (A * (q : ℤ) + h1) * extChoose (M_hi * q) (B * (q : ℤ) + h2) := by
          rw [pow_add]; exact mul_dvd_mul hd1 hd2
        by_cases hbig : l + 1 ≤ v1 + v2
        · exact dvd_mul_of_dvd_left ((pow_dvd_pow (p : ℤ) hbig).trans hd12) _
        · set w1 : ℕ := if h1 = 0 then m else h1.natAbs.factorization p
          set w2 : ℕ := if h2 = 0 then m else h2.natAbs.factorization p
          set w : ℕ := min w1 w2
          have hw_lt : w < m := by
            have hlt1 : h1 ≠ 0 → h1.natAbs.factorization p < m := fun h10 => by
              by_contra hge; push Not at hge
              have := le_trans (Nat.pow_le_pow_right hp.pos hge)
                (Nat.le_of_dvd (Int.natAbs_pos.mpr h10) (Nat.ordProj_dvd h1.natAbs p))
              omega
            have hlt2 : h2 ≠ 0 → h2.natAbs.factorization p < m := fun h20 => by
              by_contra hge; push Not at hge
              have := le_trans (Nat.pow_le_pow_right hp.pos hge)
                (Nat.le_of_dvd (Int.natAbs_pos.mpr h20) (Nat.ordProj_dvd h2.natAbs p))
              omega
            by_cases h10 : h1 = 0
            · have h20 : h2 ≠ 0 := fun h => h12_zero ⟨h10, h⟩
              simp only [w, w1, w2, if_pos h10, if_neg h20]; have := hlt2 h20; omega
            · simp only [w, w1, if_neg h10]; have := hlt1 h10; omega
          have hv_ge : m - w ≤ v1 + v2 := by
            by_cases h10 : h1 = 0
            · have h20 : h2 ≠ 0 := fun h => h12_zero ⟨h10, h⟩
              simp only [v1, v2, w, w1, w2, if_pos h10, if_neg h20]; omega
            · by_cases h20 : h2 = 0
              · simp only [v1, v2, w, w1, w2, if_neg h10, if_pos h20]; omega
              · simp only [v1, v2, w, w1, w2, if_neg h10, if_neg h20]; omega
          have hw_ge : l + 1 ≤ w := by omega
          set l' : ℕ := (w - 1) / 2
          have hl'_lt : l' < l := by omega
          set m' : ℕ := 2 * l' + 1
          have hm'_le : m' ≤ w := by omega
          set q' : ℕ := p ^ m'
          have hq'_pos : 0 < q' := pow_pos hp.pos _
          have hq'_ge : 5 ≤ q' := le_trans hp5 (Nat.le_self_pow (by omega) p)
          have hq'_2 : q' % 3 = 2 := p_odd_pow_mod3 hp2 l'
          have hMlo_mod : 3 * (M_lo % q') + 1 = 2 * q' := by
            set r' : ℕ := (2 * q' - 1) / 3
            have hr' : 3 * r' + 1 = 2 * q' := by omega
            have hq_split : q = q' * p ^ (2 * (l - l')) := by
              simp only [q, q', m, m', ← pow_add]
              congr 1; omega
            have hpe : p ^ (2 * (l - l')) % 3 = 1 := p_even_pow_mod3 hp2 (l - l')
            set s : ℕ := (p ^ (2 * (l - l')) - 1) / 3
            have hs : p ^ (2 * (l - l')) = 3 * s + 1 := by omega
            have hMeq : M_lo = 2 * s * q' + r' := by
              have : 3 * M_lo + 1 = 3 * (2 * s * q' + r') + 1 := by
                rw [hMlo_eq, hq_split, hs]; linarith
              omega
            rw [hMeq, mul_comm (2 * s), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r' < q'), hr']
          rcases ih l' hl'_lt M_lo hMlo_mod with ⟨ih_full, ih_top⟩
          have hdvd_h1 : (q' : ℤ) ∣ h1 := by
            by_cases h10 : h1 = 0
            · rw [h10]; exact dvd_zero _
            · have hle : m' ≤ h1.natAbs.factorization p := by
                simp only [w, w1, if_neg h10] at hm'_le; omega
              have hn : q' ∣ h1.natAbs :=
                (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd h1.natAbs p)
              exact Int.natCast_dvd.mpr hn
          have hdvd_h2 : (q' : ℤ) ∣ h2 := by
            by_cases h20 : h2 = 0
            · rw [h20]; exact dvd_zero _
            · have hle : m' ≤ h2.natAbs.factorization p := by
                simp only [w, w2, if_neg h20] at hm'_le; omega
              have hn : q' ∣ h2.natAbs :=
                (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd h2.natAbs p)
              exact Int.natCast_dvd.mpr hn
          rcases dvd_sub hdvd_h2 hdvd_h1 with ⟨D, hD⟩
          have hlo_dvd : (q' : ℤ) ∣ max 0 (-h1) := by
            by_cases hh : 0 ≤ -h1
            · rw [max_eq_right hh]; exact dvd_neg.mpr hdvd_h1
            · rw [max_eq_left (by omega)]; exact dvd_zero _
          have hg_eq : ∀ (Q u : ℤ),
              extChoose M_lo (Q * (q' : ℤ) + u) *
                extChoose M_lo (Q * (q' : ℤ) + u - (h2 - h1)) =
              extChoose M_lo (Q * (p : ℤ) ^ m' + u) *
                extChoose M_lo ((Q - D) * (p : ℤ) ^ m' + u) := by
            intro Q u
            rw [hD, show (q' : ℤ) = (p : ℤ) ^ m' by simp only [q', Nat.cast_pow],
              show Q * (p : ℤ) ^ m' + u - (p : ℤ) ^ m' * D = (Q - D) * (p : ℤ) ^ m' + u by ring]
          have hinner : (p : ℤ) ^ (l' + 1) ∣
              ∑ j ∈ Finset.Icc (max 0 (-h1)) ((top : ℤ) - h1),
                extChoose M_lo j * extChoose M_lo (j - (h2 - h1)) := by
            cases isTop
            · refine interval_block_dvd (rem := q' - 1) hq'_pos (by omega) _
                (fun j => extChoose M_lo j * extChoose M_lo (j - (h2 - h1)))
                (fun Q => by
                  convert ih_full Q (Q - D) using 1
                  refine Finset.sum_congr rfl fun u _ => hg_eq Q u)
                (fun Q => by
                  convert ih_full Q (Q - D) using 1
                  have hset : Finset.Icc (0 : ℤ) ((q' - 1 : ℕ) : ℤ) =
                      Finset.Icc (0 : ℤ) ((p ^ m' : ℕ) - 1 : ℤ) := by
                    congr 1; simp only [q']; omega
                  rw [hset]; exact Finset.sum_congr rfl fun u _ => hg_eq Q u)
                _ _ hlo_dvd ?_
              simp only [top, Bool.false_eq_true, ↓reduceIte]
              have hqq' : (q' : ℤ) ∣ (q : ℤ) := by
                exact_mod_cast Nat.pow_dvd_pow p (by omega : m' ≤ m)
              have hd : (q' : ℤ) ∣ (((q - 1 : ℕ) : ℤ) - h1 - ((q' - 1 : ℕ) : ℤ)) := by
                rw [show ((q - 1 : ℕ) : ℤ) - h1 - ((q' - 1 : ℕ) : ℤ) =
                  ((q : ℤ) - (q' : ℤ)) - h1 by omega]
                exact dvd_sub (dvd_sub hqq' (dvd_refl _)) hdvd_h1
              rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd),
                Int.emod_eq_of_lt (by omega) (by omega)]
            · set rem : ℕ := (q' - 2) / 3
              refine interval_block_dvd (rem := rem) hq'_pos (by omega) _
                (fun j => extChoose M_lo j * extChoose M_lo (j - (h2 - h1)))
                (fun Q => by simpa only [hg_eq] using ih_full Q (Q - D))
                (fun Q => by simpa only [hg_eq] using ih_top Q (Q - D))
                _ _ hlo_dvd ?_
              simp only [top, ↓reduceIte]
              have hqq' : (q' : ℤ) ∣ (q : ℤ) := by
                exact_mod_cast Nat.pow_dvd_pow p (by omega : m' ≤ m)
              have htdiff : (q' : ℤ) ∣ ((((q - 2) / 3 : ℕ) : ℤ) - (rem : ℤ)) := by
                have h3 : (q' : ℤ) ∣ 3 * ((((q - 2) / 3 : ℕ) : ℤ) - (rem : ℤ)) := by
                  rw [show 3 * ((((q - 2) / 3 : ℕ) : ℤ) - (rem : ℤ)) =
                    (q : ℤ) - (q' : ℤ) by omega]
                  exact dvd_sub hqq' (dvd_refl _)
                have hcop : IsCoprime (q' : ℤ) 3 := by
                  simpa only [q', Nat.cast_pow] using (coprime_prime_of_ge5 hp hp5).2.1.pow_left
                exact hcop.dvd_of_dvd_mul_left h3
              have hd : (q' : ℤ) ∣ ((((q - 2) / 3 : ℕ) : ℤ) - h1 - (rem : ℤ)) := by
                rw [show (((q - 2) / 3 : ℕ) : ℤ) - h1 - (rem : ℤ) =
                  ((((q - 2) / 3 : ℕ) : ℤ) - (rem : ℤ)) - h1 by ring]
                exact dvd_sub htdiff hdvd_h1
              rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd),
                Int.emod_eq_of_lt (by omega) (by omega)]
          exact (pow_dvd_pow (p : ℤ) (by omega : l + 1 ≤ v1 + v2 + (l' + 1))).trans
            (by rw [pow_add]; exact mul_dvd_mul hd12 hinner)
    refine ⟨fun A B => ?_, fun A B => ?_⟩
    · have hm0 := hmode false A B
      dsimp only at hm0
      rwa [if_neg Bool.false_ne_true, show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega] at hm0
    · have hm1 := hmode true A B
      dsimp only at hm1
      rwa [if_pos rfl] at hm1

/-- Zero-cancellation Vandermonde block lemma for `p = 2`: for every `l ≥ 1`, setting `m = 2 * l`
and `q = 2 ^ m`, if `3 * (M % q) + 1 = q`, then for all `A, B : ℤ`, both the full block
(`0 ≤ u ≤ q - 1`) and the top block (`0 ≤ u ≤ 2 * (M % q)`) of
`extChoose M (A * q + u) * extChoose M (B * q + u)` are divisible by `2 ^ l`. -/
private lemma vandermonde_block_dvd_two :
    ∀ (l : ℕ), 1 ≤ l → ∀ (M : ℕ), 3 * (M % 2 ^ (2 * l)) + 1 = 2 ^ (2 * l) →
      (∀ A B : ℤ, (2 : ℤ) ^ l ∣
        ∑ u ∈ Finset.Icc (0 : ℤ) ((2 ^ (2 * l) : ℕ) - 1 : ℤ),
          extChoose M (A * (2 : ℤ) ^ (2 * l) + u) *
            extChoose M (B * (2 : ℤ) ^ (2 * l) + u)) ∧
      (∀ A B : ℤ, (2 : ℤ) ^ l ∣
        ∑ u ∈ Finset.Icc (0 : ℤ) ((2 * (M % 2 ^ (2 * l)) : ℕ) : ℤ),
          extChoose M (A * (2 : ℤ) ^ (2 * l) + u) *
            extChoose M (B * (2 : ℤ) ^ (2 * l) + u)) := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl M hMmod
    set m : ℕ := 2 * l
    set q : ℕ := 2 ^ m
    have hq_ge : 4 ≤ q := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      simpa only [q] using (by omega : 4 ≤ 2 ^ m)
    set M_lo : ℕ := M % q
    set M_hi : ℕ := M / q
    have hM_eq : M = M_hi * q + M_lo := by rw [mul_comm, Nat.div_add_mod]
    have hmode : ∀ (isTop : Bool) (A B : ℤ),
        let top : ℕ := if isTop then 2 * M_lo else q - 1
        (2 : ℤ) ^ l ∣
          ∑ u ∈ Finset.Icc (0 : ℤ) (top : ℤ),
            extChoose M (A * (q : ℤ) + u) * extChoose M (B * (q : ℤ) + u) := by
      intro isTop A B top
      have htop_bounds : M_lo ≤ top ∧ top < q := by simp only [top]; split_ifs <;> omega
      rw [hM_eq, block_sum_expand q M_hi M_lo top A B]
      refine Finset.dvd_sum fun h1 hh1 => Finset.dvd_sum fun h2 hh2 => ?_
      rw [Finset.mem_Icc] at hh1 hh2
      have h1_lt : h1.natAbs < q := by omega
      have h2_lt : h2.natAbs < q := by omega
      set v1 : ℕ := if h1 = 0 then 0 else m - h1.natAbs.factorization 2
      set v2 : ℕ := if h2 = 0 then 0 else m - h2.natAbs.factorization 2
      have hd1 : (2 : ℤ) ^ v1 ∣ extChoose (M_hi * q) (A * (q : ℤ) + h1) := by
        by_cases h10 : h1 = 0
        · simp only [v1, if_pos h10, pow_zero]; exact one_dvd _
        · simp only [v1, if_neg h10]
          simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using
            extChoose_mul_pow_dvd Nat.prime_two M_hi A h1 h10 h1_lt
      have hd2 : (2 : ℤ) ^ v2 ∣ extChoose (M_hi * q) (B * (q : ℤ) + h2) := by
        by_cases h20 : h2 = 0
        · simp only [v2, if_pos h20, pow_zero]; exact one_dvd _
        · simp only [v2, if_neg h20]
          simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using
            extChoose_mul_pow_dvd Nat.prime_two M_hi B h2 h20 h2_lt
      have hd12 : (2 : ℤ) ^ (v1 + v2) ∣
          extChoose (M_hi * q) (A * (q : ℤ) + h1) * extChoose (M_hi * q) (B * (q : ℤ) + h2) := by
        rw [pow_add]; exact mul_dvd_mul hd1 hd2
      by_cases hbig : l ≤ v1 + v2
      · exact dvd_mul_of_dvd_left ((pow_dvd_pow (2 : ℤ) hbig).trans hd12) _
      -- Case A: `h1 = 0` or `h2 = 0`: the `j`-range covers the full shifted-Vandermonde support.
      by_cases hone_zero : h1 = 0 ∨ h2 = 0
      · have hlo_cov : max 0 (-h1) ≤ max 0 (h2 - h1) := by
          rcases hone_zero with rfl | rfl <;> omega
        have hhi_cov : min (M_lo : ℤ) ((M_lo : ℤ) + (h2 - h1)) ≤ (top : ℤ) - h1 := by
          rcases hone_zero with rfl | rfl <;> omega
        rw [extChoose_shifted_vandermonde M_lo (h2 - h1) _ _ hlo_cov hhi_cov]
        split_ifs with habs
        · set w : ℕ := if h1 = 0 ∧ h2 = 0 then m else (h2 - h1).natAbs.factorization 2
          have hwm : w ≤ m := by
            by_cases h00 : h1 = 0 ∧ h2 = 0
            · simp only [w, if_pos h00]; exact le_rfl
            · simp only [w, if_neg h00]
              have hne : h2 - h1 ≠ 0 := by rcases hone_zero with rfl | rfl <;> omega
              by_contra hgt; push Not at hgt
              have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) (le_of_lt hgt))
                (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Nat.ordProj_dvd (h2 - h1).natAbs 2))
              omega
          have hwdvd : (2 : ℤ) ^ w ∣ (h2 - h1) := by
            by_cases h00 : h1 = 0 ∧ h2 = 0
            · rw [h00.1, h00.2, sub_self]; exact dvd_zero _
            · simp only [w, if_neg h00]
              exact Int.natCast_dvd.mpr (Nat.ordProj_dvd (h2 - h1).natAbs 2)
          have hsc := shifted_central_dvd_p_mod3_eq2 (p := 2) (m := m) (M_lo := M_lo) (w := w)
            Nat.prime_two rfl (by rw [hMmod, Nat.mod_self]) hwm (h2 - h1) hwdvd habs
          have hexp : l ≤ v1 + v2 + (w + 1) / 2 := by
            by_cases h00 : h1 = 0 ∧ h2 = 0
            · simp only [w, if_pos h00]; omega
            · simp only [w, if_neg h00]
              rcases hone_zero with rfl | rfl
              · have h20 : h2 ≠ 0 := fun h => h00 ⟨rfl, h⟩
                simp only [v1, v2, ↓reduceIte, if_neg h20, sub_zero]; omega
              · have h10 : h1 ≠ 0 := fun h => h00 ⟨h, rfl⟩
                simp only [v1, v2, if_neg h10, ↓reduceIte, zero_sub, Int.natAbs_neg]; omega
          refine (pow_dvd_pow (2 : ℤ) hexp).trans ?_
          rw [pow_add]; exact mul_dvd_mul hd12 hsc
        · rw [mul_zero]; exact dvd_zero _
      -- Case B: BOTH `h1 ≠ 0` and `h2 ≠ 0`: apply strong induction at `l' = w / 2 < l`.
      · push Not at hone_zero
        rcases hone_zero with ⟨h10, h20⟩
        have hw1_lt : h1.natAbs.factorization 2 < m := by
          by_contra hge; push Not at hge
          have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) hge)
            (Nat.le_of_dvd (Int.natAbs_pos.mpr h10) (Nat.ordProj_dvd h1.natAbs 2))
          omega
        have hw2_lt : h2.natAbs.factorization 2 < m := by
          by_contra hge; push Not at hge
          have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) hge)
            (Nat.le_of_dvd (Int.natAbs_pos.mpr h20) (Nat.ordProj_dvd h2.natAbs 2))
          omega
        simp only [v1, v2, if_neg h10, if_neg h20] at hbig
        set w : ℕ := min (h1.natAbs.factorization 2) (h2.natAbs.factorization 2)
        have hv_sum : 1 + (m - w) ≤ v1 + v2 := by
          simp only [v1, v2, if_neg h10, if_neg h20, w]; omega
        have hw_bounds : l + 2 ≤ w ∧ w < m := by omega
        set l' : ℕ := w / 2
        have hl'_bounds : 1 ≤ l' ∧ l' < l := by omega
        set m' : ℕ := 2 * l'
        set q' : ℕ := 2 ^ m'
        have hq'_pos : 0 < q' := pow_pos (by omega) _
        have hq'_ge : 4 ≤ q' := by
          have : 2 ^ 2 ≤ 2 ^ m' := Nat.pow_le_pow_right (by omega) (by omega)
          simpa only [q'] using (by omega : 4 ≤ 2 ^ m')
        have hq'_1 : q' % 3 = 1 := p_even_pow_mod3 rfl l'
        set M_lo' : ℕ := (q' - 1) / 3
        have hMlo'_eq : 3 * M_lo' + 1 = q' := by omega
        have hMlo_mod : M_lo % q' = M_lo' := by
          have hq_sp : q = q' * 2 ^ (2 * (l - l')) := by
            simp only [q, q', m, m', ← pow_add]; congr 1; omega
          have hpe : 2 ^ (2 * (l - l')) % 3 = 1 := p_even_pow_mod3 rfl (l - l')
          have hpe_pos : 1 ≤ 2 ^ (2 * (l - l')) := Nat.one_le_pow _ _ (by omega)
          set s : ℕ := (2 ^ (2 * (l - l')) - 1) / 3
          have hs : 2 ^ (2 * (l - l')) = 3 * s + 1 := by omega
          have hMeq : M_lo = s * q' + M_lo' := by
            have : 3 * M_lo + 1 = 3 * (s * q' + M_lo') + 1 := by
              rw [hMmod, hq_sp, hs]; linarith
            omega
          rw [hMeq, mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M_lo' < q')]
        rcases ih l' hl'_bounds.2 hl'_bounds.1 M_lo (by rw [hMlo_mod, hMlo'_eq]) with
          ⟨ih_full, ih_top⟩
        have hdvd_h1 : (q' : ℤ) ∣ h1 :=
          Int.natCast_dvd.mpr
            ((Nat.pow_dvd_pow 2 (by omega : m' ≤ h1.natAbs.factorization 2)).trans
              (Nat.ordProj_dvd h1.natAbs 2))
        have hdvd_h2 : (q' : ℤ) ∣ h2 :=
          Int.natCast_dvd.mpr
            ((Nat.pow_dvd_pow 2 (by omega : m' ≤ h2.natAbs.factorization 2)).trans
              (Nat.ordProj_dvd h2.natAbs 2))
        rcases dvd_sub hdvd_h2 hdvd_h1 with ⟨D, hD⟩
        have hlo_dvd : (q' : ℤ) ∣ max 0 (-h1) := by
          by_cases hh : 0 ≤ -h1
          · rw [max_eq_right hh]; exact dvd_neg.mpr hdvd_h1
          · rw [max_eq_left (by omega)]; exact dvd_zero _
        have hg_eq : ∀ (Q u : ℤ),
            extChoose M_lo (Q * (q' : ℤ) + u) *
              extChoose M_lo (Q * (q' : ℤ) + u - (h2 - h1)) =
            extChoose M_lo (Q * (2 : ℤ) ^ m' + u) *
              extChoose M_lo ((Q - D) * (2 : ℤ) ^ m' + u) := by
          intro Q u
          rw [hD, show (q' : ℤ) = (2 : ℤ) ^ m' by simp only [q', Nat.cast_pow, Nat.cast_ofNat],
            show Q * (2 : ℤ) ^ m' + u - (2 : ℤ) ^ m' * D = (Q - D) * (2 : ℤ) ^ m' + u by ring]
        have hinner : (2 : ℤ) ^ l' ∣
            ∑ j ∈ Finset.Icc (max 0 (-h1)) ((top : ℤ) - h1),
              extChoose M_lo j * extChoose M_lo (j - (h2 - h1)) := by
          cases isTop
          · refine interval_block_dvd (rem := q' - 1) hq'_pos (by omega) _
              (fun j => extChoose M_lo j * extChoose M_lo (j - (h2 - h1)))
              (fun Q => by simpa only [hg_eq] using ih_full Q (Q - D))
              (fun Q => by
                simpa only [hg_eq, show ((q' - 1 : ℕ) : ℤ) = (q' : ℤ) - 1 by omega] using
                  ih_full Q (Q - D))
              _ _ hlo_dvd ?_
            simp only [top, Bool.false_eq_true, ↓reduceIte]
            have hqq' : (q' : ℤ) ∣ (q : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow 2 (by omega : m' ≤ m)
            have hd : (q' : ℤ) ∣ (((q - 1 : ℕ) : ℤ) - h1 - ((q' - 1 : ℕ) : ℤ)) := by
              rw [show ((q - 1 : ℕ) : ℤ) - h1 - ((q' - 1 : ℕ) : ℤ) =
                ((q : ℤ) - (q' : ℤ)) - h1 by omega]
              exact dvd_sub (dvd_sub hqq' (dvd_refl _)) hdvd_h1
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd),
              Int.emod_eq_of_lt (by omega) (by omega)]
          · rw [hMlo_mod] at ih_top
            refine interval_block_dvd (rem := 2 * M_lo') hq'_pos (by omega) _
              (fun j => extChoose M_lo j * extChoose M_lo (j - (h2 - h1)))
              (fun Q => by simpa only [hg_eq] using ih_full Q (Q - D))
              (fun Q => by simpa only [hg_eq] using ih_top Q (Q - D))
              _ _ hlo_dvd ?_
            simp only [top, ↓reduceIte]
            have hMdiff : (q' : ℤ) ∣ ((M_lo : ℤ) - (M_lo' : ℤ)) := by
              have : M_lo = q' * (M_lo / q') + M_lo' := by
                rw [← hMlo_mod, Nat.div_add_mod]
              have hz : (M_lo : ℤ) = (q' : ℤ) * ((M_lo / q' : ℕ) : ℤ) + (M_lo' : ℤ) := by
                exact_mod_cast this
              exact ⟨((M_lo / q' : ℕ) : ℤ), by linarith⟩
            have hd : (q' : ℤ) ∣ (((2 * M_lo : ℕ) : ℤ) - h1 - ((2 * M_lo' : ℕ) : ℤ)) := by
              rw [show ((2 * M_lo : ℕ) : ℤ) - h1 - ((2 * M_lo' : ℕ) : ℤ) =
                2 * ((M_lo : ℤ) - (M_lo' : ℤ)) - h1 by omega]
              exact dvd_sub (dvd_mul_of_dvd_right hMdiff 2) hdvd_h1
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd),
              Int.emod_eq_of_lt (by omega) (by omega)]
        refine (pow_dvd_pow (2 : ℤ) (by omega : l ≤ v1 + v2 + l')).trans ?_
        rw [pow_add]; exact mul_dvd_mul hd12 hinner
    refine ⟨fun A B => ?_, fun A B => ?_⟩
    · have hm0 := hmode false A B
      dsimp only at hm0
      rwa [if_neg Bool.false_ne_true, show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega] at hm0
    · have hm1 := hmode true A B
      dsimp only at hm1
      rwa [if_pos rfl] at hm1

/-- Expansion of `∑_{k = 0}^{2*M} (Δ² f_k)^2` into `∑_{r, s = 2}^{2*M} c_r * c_s * I(r, s)`. -/
private lemma square_sum_bilinear_expand (M : ℕ) :
    (∑ k ∈ Finset.Icc 0 (2 * M),
      ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
        2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2) =
    ∑ r ∈ Finset.Icc 2 (2 * M), ∑ s ∈ Finset.Icc 2 (2 * M),
      evenBinomDiff (3 * M + 1) r * evenBinomDiff (3 * M + 1) s *
        ∑ k ∈ Finset.Icc (0 : ℤ) ((2 * M : ℕ) : ℤ),
          extChoose M (k - (r : ℤ)) * extChoose M (k - (s : ℤ)) := by
  have hterm' : ∀ k ∈ Finset.Icc 0 (2 * M),
      ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
        2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2 =
      ∑ r ∈ Finset.Icc 2 (2 * M), ∑ s ∈ Finset.Icc 2 (2 * M),
        evenBinomDiff (3 * M + 1) r * evenBinomDiff (3 * M + 1) s *
          (extChoose M ((k : ℤ) - (r : ℤ)) * extChoose M ((k : ℤ) - (s : ℤ))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hd : (-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
        2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ) =
        ∑ r ∈ Finset.Icc 2 (2 * M),
          extChoose M ((k : ℤ) - (r : ℤ)) * evenBinomDiff (3 * M + 1) r := by
      rw [second_diff_vandermonde M k]
      have hcongr : (∑ r ∈ Finset.Icc 2 k,
          (Nat.choose M (k - r) : ℤ) * evenBinomDiff (3 * M + 1) r) =
          ∑ r ∈ Finset.Icc 2 k,
            extChoose M ((k : ℤ) - (r : ℤ)) * evenBinomDiff (3 * M + 1) r :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Icc] at hr
          rw [show (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) by omega, extChoose_natCast]
      rw [hcongr]
      refine Finset.sum_subset (fun r hr => by rw [Finset.mem_Icc] at hr ⊢; omega) ?_
      intro r hr hnr
      rw [Finset.mem_Icc] at hr hnr
      rw [extChoose_of_neg M (by omega), zero_mul]
    rw [hd, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl hterm', Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 _ k2 _ h; exact Int.ofNat.inj h
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg hj.1⟩

/-- Divisibility of the square sum `∑_{k = 0}^{2*M} (Δ² f_k)^2`:
* odd `p ≡ 1 (mod 3)`, `p ^ a = 3 * M + 1`: divisible by `p ^ 4`;
* odd `p ≡ 2 (mod 3)`, `p ^ (2 * b) = 3 * M + 1`: divisible by `p ^ (b + 4)`;
* `p = 2`, `2 ^ (2 * b) = 3 * M + 1` (`b ≥ 1`): divisible by `2 ^ (b + 4)`. -/
private lemma square_sum_dvd_odd {p a M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 1 ≤ a)
    (hq : p ^ a = 3 * M + 1) :
    (p : ℤ) ^ (a + 4) ∣
      (4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ)) *
        ∑ k ∈ Finset.Icc 0 (2 * M),
          ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
            2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2 := by
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd => by rcases (hp.dvd_iff_eq (by omega)).mp hd with rfl; omega
    omega
  rw [square_sum_bilinear_expand M, hq.symm]
  have hc_dvd : ∀ r ∈ Finset.Icc 2 (2 * M),
      r.factorization p < a ∧
      (p : ℤ) ^ (max 2 (a - r.factorization p + 1)) ∣ evenBinomDiff (p ^ a) r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrq : r < p ^ a := by omega
    have hva : r.factorization p < a := by
      by_contra hge; push Not at hge
      have := le_trans (Nat.pow_le_pow_right hp.pos hge)
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r p))
      omega
    exact ⟨hva, (pow_dvd_pow (p : ℤ) (by omega)).trans
      (evenBinomDiff_dvd_prime hp (by omega) hrq)⟩
  rcases hp3 with hp1 | hp2
  · have hcb : (p : ℤ) ^ a ∣
        4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) :=
      dvd_mul_of_dvd_right (centralBinom_dvd_p_mod3_eq1 hp hp1 hq) _
    rw [pow_add]
    refine mul_dvd_mul hcb (Finset.dvd_sum fun r hr => Finset.dvd_sum fun s hs => ?_)
    have hdr := (pow_dvd_pow (p : ℤ) (le_max_left 2 _)).trans (hc_dvd r hr).2
    have hds := (pow_dvd_pow (p : ℤ) (le_max_left 2 _)).trans (hc_dvd s hs).2
    have h4 : (p : ℤ) ^ 4 ∣ evenBinomDiff (p ^ a) r * evenBinomDiff (p ^ a) s := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact mul_dvd_mul hdr hds
    exact dvd_mul_of_dvd_left h4 _
  · have ha_even : ∃ b : ℕ, 1 ≤ b ∧ a = 2 * b := by
      refine ⟨a / 2, ?_, ?_⟩
      · by_contra h0
        have ha1 : a = 1 := by omega
        rw [ha1, pow_one] at hq; omega
      · by_contra hodd
        have hk : a = 2 * (a / 2) + 1 := by omega
        have := p_odd_pow_mod3 hp2 (a / 2)
        rw [← hk, hq] at this; omega
    rcases ha_even with ⟨b, hb1, rfl⟩
    have hcb : (p : ℤ) ^ b ∣
        4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) :=
      dvd_mul_of_dvd_right (centralBinom_dvd_p_mod3_eq2_odd hp hp2 (by omega) hq) _
    rw [show 2 * b + 4 = b + (b + 4) by omega, pow_add]
    refine mul_dvd_mul hcb (Finset.dvd_sum fun r hr => Finset.dvd_sum fun s hs => ?_)
    rcases hc_dvd r hr with ⟨hvr_lt, hdr⟩
    rcases hc_dvd s hs with ⟨hvs_lt, hds⟩
    set vr : ℕ := r.factorization p
    set vs : ℕ := s.factorization p
    set er : ℕ := max 2 (2 * b - vr + 1)
    set es : ℕ := max 2 (2 * b - vs + 1)
    have hcrs : (p : ℤ) ^ (er + es) ∣ evenBinomDiff (p ^ (2 * b)) r *
        evenBinomDiff (p ^ (2 * b)) s := by rw [pow_add]; exact mul_dvd_mul hdr hds
    set vm : ℕ := min vr vs
    by_cases hvm0 : vm = 0
    · have hge : b + 4 ≤ er + es := by
        have : vr = 0 ∨ vs = 0 := by simp only [vm] at hvm0; omega
        rcases this with h0 | h0 <;> simp only [er, es, h0] <;> omega
      exact dvd_mul_of_dvd_left ((pow_dvd_pow (p : ℤ) hge).trans hcrs) _
    · set l : ℕ := (vm - 1) / 2
      have hl_lt : l < b := by omega
      set m : ℕ := 2 * l + 1
      set q' : ℕ := p ^ m
      have hq'_pos : 0 < q' := pow_pos hp.pos _
      have hq'_ge : 5 ≤ q' := le_trans hp5 (Nat.le_self_pow (by omega) p)
      have hq'_2 : q' % 3 = 2 := p_odd_pow_mod3 hp2 l
      have hM_mod : 3 * (M % q') + 1 = 2 * q' := by
        set r' : ℕ := (2 * q' - 1) / 3
        have hr' : 3 * r' + 1 = 2 * q' := by omega
        have hsp : p ^ (2 * b) = q' * p ^ (2 * (b - 1 - l) + 1) := by
          simp only [q', m, ← pow_add]; congr 1; omega
        have hpo : p ^ (2 * (b - 1 - l) + 1) % 3 = 2 := p_odd_pow_mod3 hp2 (b - 1 - l)
        set t : ℕ := (p ^ (2 * (b - 1 - l) + 1) - 2) / 3
        have ht : p ^ (2 * (b - 1 - l) + 1) = 3 * t + 2 := by omega
        have hMeq : M = t * q' + r' := by
          have : 3 * M + 1 = 3 * (t * q' + r') + 1 := by rw [← hq, hsp, ht]; linarith
          omega
        rw [hMeq, mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r' < q'), hr']
      rcases vandermonde_block_dvd_odd hp hp2 (by omega) l M hM_mod with ⟨hbf, hbt⟩
      rw [Finset.mem_Icc] at hr hs
      have hdr' : q' ∣ r :=
        (Nat.pow_dvd_pow p (by omega : m ≤ vr)).trans (Nat.ordProj_dvd r p)
      have hds' : q' ∣ s :=
        (Nat.pow_dvd_pow p (by omega : m ≤ vs)).trans (Nat.ordProj_dvd s p)
      rcases hdr' with ⟨Ar, hAr⟩
      rcases hds' with ⟨As, hAs⟩
      set rem : ℕ := (q' - 2) / 3
      have h2M_mod : ((2 * M : ℕ) : ℤ) % (q' : ℤ) = (rem : ℤ) := by
        have hd : (q' : ℤ) ∣ (((2 * M : ℕ) : ℤ) - (rem : ℤ)) := by
          have h3 : (q' : ℤ) ∣ 3 * (((2 * M : ℕ) : ℤ) - (rem : ℤ)) := by
            have hqq' : (q' : ℤ) ∣ ((p ^ (2 * b) : ℕ) : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow p (by omega : m ≤ 2 * b)
            rw [show 3 * (((2 * M : ℕ) : ℤ) - (rem : ℤ)) =
              2 * ((p ^ (2 * b) : ℕ) : ℤ) - (q' : ℤ) by omega]
            exact dvd_sub (dvd_mul_of_dvd_right hqq' 2) (dvd_refl _)
          exact (coprime_prime_of_ge5 hp hp5).2.1.pow_left.dvd_of_dvd_mul_left h3
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd),
          Int.emod_eq_of_lt (by omega) (by omega)]
      have hg_eq : ∀ Q u : ℤ,
          extChoose M (Q * (q' : ℤ) + u - ((q' * Ar : ℕ) : ℤ)) *
            extChoose M (Q * (q' : ℤ) + u - ((q' * As : ℕ) : ℤ)) =
          extChoose M ((Q - (Ar : ℤ)) * (p : ℤ) ^ m + u) *
            extChoose M ((Q - (As : ℤ)) * (p : ℤ) ^ m + u) := fun Q u => by
        have hqp : (q' : ℤ) = (p : ℤ) ^ m := by simp only [q', Nat.cast_pow]
        push_cast; rw [hqp]; ring_nf
      have hI : (p : ℤ) ^ (l + 1) ∣
          ∑ k ∈ Finset.Icc (0 : ℤ) ((2 * M : ℕ) : ℤ),
            extChoose M (k - ((q' * Ar : ℕ) : ℤ)) * extChoose M (k - ((q' * As : ℕ) : ℤ)) :=
        interval_block_dvd (rem := rem) hq'_pos (by omega) _ _
          (fun Q => by simpa only [hg_eq] using hbf (Q - Ar) (Q - As))
          (fun Q => by simpa only [hg_eq] using hbt (Q - Ar) (Q - As))
          0 _ (dvd_zero _) h2M_mod
      have hexp : b + 4 ≤ er + es + (l + 1) := by
        simp only [er, es, l, vm]; omega
      rw [← hAr, ← hAs] at hI
      refine (pow_dvd_pow (p : ℤ) hexp).trans ?_
      rw [pow_add]; exact mul_dvd_mul hcrs hI

private lemma square_sum_dvd_two {b M : ℕ} (hb : 1 ≤ b) (hq : 2 ^ (2 * b) = 3 * M + 1) :
    (2 : ℤ) ^ (2 * b + 7) ∣
      (4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ)) *
        ∑ k ∈ Finset.Icc 0 (2 * M),
          ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
            2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2 := by
  have hpref : (2 : ℤ) ^ (b + 3) ∣
      4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) := by
    rw [show b + 3 = 2 + (b + 1) by omega, pow_add, mul_assoc]
    exact mul_dvd_mul ⟨1, by norm_num⟩ (dvd_mul_of_dvd_right (centralBinom_dvd_two hq) _)
  rw [show 2 * b + 7 = (b + 3) + (b + 4) by omega, pow_add,
    square_sum_bilinear_expand M, hq.symm]
  refine mul_dvd_mul hpref (Finset.dvd_sum fun r hr => Finset.dvd_sum fun s hs => ?_)
  have hc_bound : ∀ x ∈ Finset.Icc 2 (2 * M),
      let e : ℕ := if x ≤ 2 ^ (2 * b - 1) then 2 * b - x.factorization 2 + 3
        else 2 * b - x.factorization 2 + 2
      4 ≤ e ∧ x.factorization 2 < 2 * b ∧ (2 : ℤ) ^ e ∣ evenBinomDiff (2 ^ (2 * b)) x := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hvx : x.factorization 2 < 2 * b := by
      by_contra hge; push Not at hge
      have := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) hge)
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x 2))
      omega
    rcases evenBinomDiff_dvd_two hb (by omega : 1 ≤ x) (by omega : 4 * x < 3 * 2 ^ (2 * b)) with
      ⟨h1, h2⟩
    by_cases hle : x ≤ 2 ^ (2 * b - 1)
    · simp only [if_pos hle]; exact ⟨by omega, hvx, h1 hle⟩
    · simp only [if_neg hle]
      rcases h2 (by omega) with ⟨hvx3, hd⟩
      exact ⟨by omega, hvx, hd⟩
  rcases hc_bound r hr with ⟨her4, hvr_lt, hdr⟩
  rcases hc_bound s hs with ⟨hes4, hvs_lt, hds⟩
  set er : ℕ := if r ≤ 2 ^ (2 * b - 1) then 2 * b - r.factorization 2 + 3
    else 2 * b - r.factorization 2 + 2
  set es : ℕ := if s ≤ 2 ^ (2 * b - 1) then 2 * b - s.factorization 2 + 3
    else 2 * b - s.factorization 2 + 2
  have hcrs : (2 : ℤ) ^ (er + es) ∣
      evenBinomDiff (2 ^ (2 * b)) r * evenBinomDiff (2 ^ (2 * b)) s := by
    rw [pow_add]; exact mul_dvd_mul hdr hds
  set vm : ℕ := min (r.factorization 2) (s.factorization 2)
  set l : ℕ := vm / 2
  have hexp : b + 4 ≤ er + es + l := by
    have her_ge : 2 * b - r.factorization 2 + 2 ≤ er := by simp only [er]; split_ifs <;> omega
    have hes_ge : 2 * b - s.factorization 2 + 2 ≤ es := by simp only [es]; split_ifs <;> omega
    omega
  by_cases hl0 : l = 0
  · rw [hl0, add_zero] at hexp
    exact dvd_mul_of_dvd_left ((pow_dvd_pow (2 : ℤ) hexp).trans hcrs) _
  · have hl_bounds : 1 ≤ l ∧ l < b := by omega
    set m : ℕ := 2 * l
    set q' : ℕ := 2 ^ m
    have hq'_pos : 0 < q' := pow_pos (by omega) _
    have hq'_ge : 4 ≤ q' := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      simpa only [q'] using (by omega : 4 ≤ 2 ^ m)
    have hq'_1 : q' % 3 = 1 := p_even_pow_mod3 rfl l
    set M_lo : ℕ := (q' - 1) / 3
    have hMlo_eq : 3 * M_lo + 1 = q' := by omega
    have hM_mod : M % q' = M_lo := by
      have hsp : 2 ^ (2 * b) = q' * 2 ^ (2 * (b - l)) := by
        simp only [q', m, ← pow_add]; congr 1; omega
      have hpe : 2 ^ (2 * (b - l)) % 3 = 1 := p_even_pow_mod3 rfl (b - l)
      have hpe_pos : 1 ≤ 2 ^ (2 * (b - l)) := Nat.one_le_pow _ _ (by omega)
      set t : ℕ := (2 ^ (2 * (b - l)) - 1) / 3
      have ht : 2 ^ (2 * (b - l)) = 3 * t + 1 := by omega
      have hMeq : M = t * q' + M_lo := by
        have : 3 * M + 1 = 3 * (t * q' + M_lo) + 1 := by rw [← hq, hsp, ht]; linarith
        omega
      rw [hMeq, mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M_lo < q')]
    rcases vandermonde_block_dvd_two l hl_bounds.1 M (by rw [hM_mod, hMlo_eq]) with ⟨hbf, hbt⟩
    rw [hM_mod] at hbt
    have hdr' : q' ∣ r :=
      (Nat.pow_dvd_pow 2 (by omega : m ≤ r.factorization 2)).trans (Nat.ordProj_dvd r 2)
    have hds' : q' ∣ s :=
      (Nat.pow_dvd_pow 2 (by omega : m ≤ s.factorization 2)).trans (Nat.ordProj_dvd s 2)
    rcases hdr' with ⟨Ar, hAr⟩
    rcases hds' with ⟨As, hAs⟩
    have h2M_mod : ((2 * M : ℕ) : ℤ) % (q' : ℤ) = ((2 * M_lo : ℕ) : ℤ) := by
      have hd : (q' : ℤ) ∣ (((2 * M : ℕ) : ℤ) - ((2 * M_lo : ℕ) : ℤ)) := by
        have : M = q' * (M / q') + M_lo := by rw [← hM_mod, Nat.div_add_mod]
        have hz : (M : ℤ) = (q' : ℤ) * ((M / q' : ℕ) : ℤ) + (M_lo : ℤ) := by
          exact_mod_cast this
        exact ⟨2 * ((M / q' : ℕ) : ℤ), by push_cast; linarith⟩
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd),
        Int.emod_eq_of_lt (by omega) (by omega)]
    have hg_eq : ∀ Q u : ℤ,
        extChoose M (Q * (q' : ℤ) + u - ((q' * Ar : ℕ) : ℤ)) *
          extChoose M (Q * (q' : ℤ) + u - ((q' * As : ℕ) : ℤ)) =
        extChoose M ((Q - (Ar : ℤ)) * (2 : ℤ) ^ m + u) *
          extChoose M ((Q - (As : ℤ)) * (2 : ℤ) ^ m + u) := fun Q u => by
      have hqp : (q' : ℤ) = (2 : ℤ) ^ m := by simp only [q', Nat.cast_pow, Nat.cast_ofNat]
      push_cast; rw [hqp]; ring_nf
    have hI : (2 : ℤ) ^ l ∣
        ∑ k ∈ Finset.Icc (0 : ℤ) ((2 * M : ℕ) : ℤ),
          extChoose M (k - ((q' * Ar : ℕ) : ℤ)) * extChoose M (k - ((q' * As : ℕ) : ℤ)) :=
      interval_block_dvd (rem := 2 * M_lo) hq'_pos (by omega) _ _
        (fun Q => by simpa only [hg_eq] using hbf (Q - Ar) (Q - As))
        (fun Q => by simpa only [hg_eq] using hbt (Q - Ar) (Q - As))
        0 _ (dvd_zero _) h2M_mod
    rw [← hAr, ← hAs] at hI
    refine (pow_dvd_pow (2 : ℤ) hexp).trans ?_
    rw [pow_add]; exact mul_dvd_mul hcrs hI

/-- Odd-prime case of Sun's prime-power supercongruence: for every odd prime `p` and every
`a ≥ 1` with `p ^ a ≡ 1 (mod 3)`, `S(⌊2 * p ^ a / 3⌋) ≡ 8 * p ^ a (mod p ^ (a + 4))`. -/
theorem sun_supercongruence_odd (p a : ℕ) (hp : p.Prime) (hp_odd : p ≠ 2) (ha : 1 ≤ a)
    (hmod : p ^ a % 3 = 1) :
    sunCubicSum (2 * p ^ a / 3) ≡ 8 * (p : ℤ) ^ a [ZMOD (p : ℤ) ^ (a + 4)] := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have hp3 : p = 3 := by
      rcases (by omega : p = 3 ∨ p = 4) with rfl | rfl
      · rfl
      · exfalso; exact not_prime_four hp
    rw [hp3, show a = (a - 1) + 1 by omega, pow_succ, Nat.mul_mod_left] at hmod
    omega
  set M : ℕ := (p ^ a - 1) / 3
  have hq : p ^ a = 3 * M + 1 := by omega
  have h2M : 2 * p ^ a / 3 = 2 * M := by omega
  rw [h2M, Int.modEq_iff_dvd]
  suffices h3 : (p : ℤ) ^ (a + 4) ∣ 3 * (8 * (p : ℤ) ^ a - sunCubicSum (2 * M)) by
    have hcop : IsCoprime ((p : ℤ) ^ (a + 4)) 3 :=
      ((coprime_prime_of_ge5 hp (by omega)).2.1).pow_left
    exact hcop.dvd_of_dvd_mul_left h3
  set pref : ℤ := 4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ)
  set closed : ℤ := 4 * (Nat.choose (5 * M + 1) M : ℤ) - (Nat.choose (8 * M + 1) (4 * M) : ℤ) +
    4 * ((-1 : ℤ) ^ M - 1) * (Nat.choose (2 * M) M : ℤ)
  set sqSum : ℤ := ∑ k ∈ Finset.Icc 0 (2 * M),
    ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
      2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2
  have hS : 3 * sunCubicSum (2 * M) = pref * closed + pref * sqSum := by
    rw [sunCubicSum_eq_range, andersen_factorization (2 * M + 1)]
    have hsd := second_difference_identity M
    have h1 : 2 * (2 * M + 1) = 4 * M + 2 := by omega
    rw [h1]
    push_cast
    calc
      3 * (4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) *
          (sunQuotient (2 * M + 1) : ℤ))
          = pref * (3 * (sunQuotient (2 * M + 1) : ℤ)) := by simp only [pref]; ring
      _ = pref * (closed + sqSum) := by rw [hsd]
      _ = pref * closed + pref * sqSum := by ring
  have hclosed : (p : ℤ) ^ (a + 4) ∣ (pref * closed - 24 * (p : ℤ) ^ a) := by
    refine isPadicZeroMod_intCast_dvd ?_
    have hcp := closed_part_eq_eight_q_mul_closedFactor M
    dsimp only at hcp
    have hrew : ((pref * closed - 24 * (p : ℤ) ^ a : ℤ) : ℚ) =
        8 * (p : ℚ) ^ a * (closedFactor M - 3) := by
      have hpcast : (pref : ℚ) * (closed : ℚ) = 8 * ((3 * M + 1 : ℕ) : ℚ) * closedFactor M := by
        simpa only [pref, closed, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast] using hcp
      push_cast; rw [hpcast, ← hq]; push_cast; ring
    rw [hrew, mul_assoc]
    have h8 : IsPadicZeroMod p 0 (8 : ℚ) := isPadicZeroMod_ofNat p 8
    have hpa : IsPadicZeroMod p a ((p : ℚ) ^ a) := by
      rw [← Int.cast_natCast, ← Int.cast_pow]
      exact isPadicZeroMod_intCast p a ((p : ℤ) ^ a) (dvd_refl _)
    have hw := closedFactor_mod_p4_odd hp hp5 ha hq
    simpa only [zero_add] using isPadicZeroMod_mul h8 (isPadicZeroMod_mul hpa hw)
  have hsq : (p : ℤ) ^ (a + 4) ∣ pref * sqSum := square_sum_dvd_odd hp hp5 ha hq
  have hcomb : 3 * (8 * (p : ℤ) ^ a - sunCubicSum (2 * M)) =
      -((pref * closed - 24 * (p : ℤ) ^ a) + pref * sqSum) := by linarith
  rw [hcomb]
  exact dvd_neg.mpr (dvd_add hclosed hsq)

/-- Unconditional `2`-adic next-term refinement of Sun's supercongruence: for every `b ≥ 1`,
`S(⌊2 * 2 ^ (2 * b) / 3⌋) ≡ 8 * 2 ^ (2 * b) + 2 ^ (2 * b + 6) (mod 2 ^ (2 * b + 7))`. -/
theorem sun_supercongruence_two_next_term (b : ℕ) (hb : 1 ≤ b) :
    sunCubicSum (2 * 2 ^ (2 * b) / 3) ≡
      8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) [ZMOD (2 : ℤ) ^ (2 * b + 7)] := by
  have hmod : 2 ^ (2 * b) % 3 = 1 := p_even_pow_mod3 rfl b
  have h2b_pos : 1 ≤ 2 ^ (2 * b) := Nat.one_le_pow _ _ (by omega)
  set M : ℕ := (2 ^ (2 * b) - 1) / 3
  have hq : 2 ^ (2 * b) = 3 * M + 1 := by omega
  have h2M : 2 * 2 ^ (2 * b) / 3 = 2 * M := by omega
  rw [h2M, Int.modEq_iff_dvd]
  suffices h3 : (2 : ℤ) ^ (2 * b + 7) ∣
      3 * (8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) - sunCubicSum (2 * M)) by
    have hcop : IsCoprime ((2 : ℤ) ^ (2 * b + 7)) 3 :=
      (Nat.isCoprime_iff_coprime.mpr (by norm_num : Nat.Coprime 2 3)).pow_left
    exact hcop.dvd_of_dvd_mul_left h3
  set pref : ℤ := 4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ)
  set closed : ℤ := 4 * (Nat.choose (5 * M + 1) M : ℤ) - (Nat.choose (8 * M + 1) (4 * M) : ℤ) +
    4 * ((-1 : ℤ) ^ M - 1) * (Nat.choose (2 * M) M : ℤ)
  set sqSum : ℤ := ∑ k ∈ Finset.Icc 0 (2 * M),
    ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
      2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2
  have hS : 3 * sunCubicSum (2 * M) = pref * closed + pref * sqSum := by
    rw [sunCubicSum_eq_range, andersen_factorization (2 * M + 1)]
    have hsd := second_difference_identity M
    rw [show 2 * (2 * M + 1) = 4 * M + 2 by omega]
    push_cast
    calc
      3 * (4 * (2 * (M : ℤ) + 1) * (Nat.choose (4 * M + 2) (2 * M + 1) : ℤ) *
          (sunQuotient (2 * M + 1) : ℤ))
          = pref * (3 * (sunQuotient (2 * M + 1) : ℤ)) := by simp only [pref]; ring
      _ = pref * (closed + sqSum) := by rw [hsd]
      _ = pref * closed + pref * sqSum := by ring
  have hclosed : (2 : ℤ) ^ (2 * b + 7) ∣ (pref * closed - 88 * (2 : ℤ) ^ (2 * b)) := by
    refine isPadicZeroMod_intCast_dvd ?_
    have hcp := closed_part_eq_eight_q_mul_closedFactor M
    dsimp only at hcp
    have hrew : ((pref * closed - 88 * (2 : ℤ) ^ (2 * b) : ℤ) : ℚ) =
        (2 : ℚ) ^ (2 * b + 3) * (closedFactor M - 11) := by
      have hpcast : (pref : ℚ) * (closed : ℚ) = 8 * ((3 * M + 1 : ℕ) : ℚ) * closedFactor M := by
        simpa only [pref, closed, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast] using hcp
      push_cast; rw [hpcast, ← hq, pow_add]; push_cast; ring
    rw [hrew]
    have hpow : IsPadicZeroMod 2 (2 * b + 3) ((2 : ℚ) ^ (2 * b + 3)) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using
        isPadicZeroMod_intCast 2 (2 * b + 3) ((2 : ℤ) ^ (2 * b + 3)) (dvd_refl _)
    simpa only [show 2 * b + 3 + 4 = 2 * b + 7 by omega] using
      isPadicZeroMod_mul hpow (closedFactor_mod_16_two hb hq)
  have hsq : (2 : ℤ) ^ (2 * b + 7) ∣ pref * sqSum := square_sum_dvd_two hb hq
  have hcomb : 3 * (8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) - sunCubicSum (2 * M)) =
      (2 : ℤ) ^ (2 * b + 7) - (pref * closed - 88 * (2 : ℤ) ^ (2 * b)) - pref * sqSum := by
    have h6 : (2 : ℤ) ^ (2 * b + 6) = 64 * (2 : ℤ) ^ (2 * b) := by rw [pow_add]; ring
    have h7 : (2 : ℤ) ^ (2 * b + 7) = 128 * (2 : ℤ) ^ (2 * b) := by rw [pow_add]; ring
    linarith
  rw [hcomb]
  exact dvd_sub (dvd_sub (dvd_refl _) hclosed) hsq

/-- Even-prime case (`p = 2`) of Sun's prime-power supercongruence: for every `a ≥ 1` with
`2 ^ a ≡ 1 (mod 3)`, `S(⌊2 * 2 ^ a / 3⌋) ≡ 8 * 2 ^ a (mod 2 ^ (a + 6))`. -/
theorem sun_supercongruence_two (a : ℕ) (ha : 1 ≤ a) (hmod : 2 ^ a % 3 = 1) :
    sunCubicSum (2 * 2 ^ a / 3) ≡ 8 * (2 : ℤ) ^ a [ZMOD (2 : ℤ) ^ (a + 6)] := by
  have ha_even : a = 2 * (a / 2) := by
    by_contra hodd
    have hk : a = 2 * (a / 2) + 1 := by omega
    have := p_odd_pow_mod3 (p := 2) rfl (a / 2)
    rw [← hk] at this; omega
  have hb : 1 ≤ a / 2 := by omega
  set b : ℕ := a / 2
  rw [ha_even]
  have hnext := sun_supercongruence_two_next_term b hb
  rw [Int.modEq_iff_dvd] at hnext ⊢
  have hdvd : (2 : ℤ) ^ (2 * b + 6) ∣
      (8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) - sunCubicSum (2 * 2 ^ (2 * b) / 3)) :=
    (pow_dvd_pow (2 : ℤ) (by omega : 2 * b + 6 ≤ 2 * b + 7)).trans hnext
  have hr : 8 * (2 : ℤ) ^ (2 * b) - sunCubicSum (2 * 2 ^ (2 * b) / 3) =
      (8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) - sunCubicSum (2 * 2 ^ (2 * b) / 3)) -
        (2 : ℤ) ^ (2 * b + 6) := by ring
  rw [hr]
  exact dvd_sub hdvd (dvd_refl _)

/-- Zhi-Wei Sun's prime-power cubic-binomial supercongruence (Conjecture 1.3, eq. (1.18),
*Sci. China Math.* 54 (2011), 2509--2535; Conjecture A2(i) in arXiv:0911.5665; Conjecture 21(iii),
*Nanjing Univ. J. Math. Biquarterly* 36 (2019), 1--99; OEIS A173774): for every prime `p` and
every positive integer `a` with `p ^ a ≡ 1 (mod 3)`,
`∑_{k = 0}^{⌊2 * p ^ a / 3⌋} (21 * k + 8) * binom(2 * k, k) ^ 3 ≡ 8 * p ^ a`
modulo `p ^ (a + 5 + (-1) ^ p)`. -/
theorem sun_supercongruence (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hmod : p ^ a % 3 = 1) :
    (∑ k ∈ Finset.Icc 0 (2 * p ^ a / 3),
      (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) ≡
      8 * (p : ℤ) ^ a [ZMOD (p : ℤ) ^ ((a : ℤ) + 5 + (-1 : ℤ) ^ p).toNat] := by
  change sunCubicSum (2 * p ^ a / 3) ≡ _ [ZMOD _]
  by_cases hp2 : p = 2
  · subst hp2
    have hexp : ((a : ℤ) + 5 + (-1 : ℤ) ^ 2).toNat = a + 6 := by norm_num; omega
    rw [hexp]
    exact sun_supercongruence_two a ha hmod
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hexp : ((a : ℤ) + 5 + (-1 : ℤ) ^ p).toNat = a + 4 := by
      rw [hodd.neg_one_pow]; omega
    rw [hexp]
    exact sun_supercongruence_odd p a hp hp2 ha hmod

/-- Unconditional sharpness of the `2`-adic exponent `a + 6 = 2 * b + 6` for every `b ≥ 1`. -/
theorem sun_supercongruence_two_sharp (b : ℕ) (hb : 1 ≤ b) :
    (2 : ℤ) ^ (2 * b + 6) ∣ (sunCubicSum (2 * 2 ^ (2 * b) / 3) - 8 * (2 : ℤ) ^ (2 * b)) ∧
    ¬ (2 : ℤ) ^ (2 * b + 7) ∣ (sunCubicSum (2 * 2 ^ (2 * b) / 3) - 8 * (2 : ℤ) ^ (2 * b)) := by
  have hnext := sun_supercongruence_two_next_term b hb
  rw [Int.modEq_iff_dvd] at hnext
  set Δ : ℤ := sunCubicSum (2 * 2 ^ (2 * b) / 3) - 8 * (2 : ℤ) ^ (2 * b)
  have hd7 : (2 : ℤ) ^ (2 * b + 7) ∣ ((2 : ℤ) ^ (2 * b + 6) - Δ) := by
    simpa only [Δ, show 8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) -
      sunCubicSum (2 * 2 ^ (2 * b) / 3) = (2 : ℤ) ^ (2 * b + 6) -
      (sunCubicSum (2 * 2 ^ (2 * b) / 3) - 8 * (2 : ℤ) ^ (2 * b)) by ring] using hnext
  refine ⟨?_, fun hc => ?_⟩
  · have hd6 := (pow_dvd_pow (2 : ℤ) (by omega : 2 * b + 6 ≤ 2 * b + 7)).trans hd7
    rw [show Δ = (2 : ℤ) ^ (2 * b + 6) - ((2 : ℤ) ^ (2 * b + 6) - Δ) by ring]
    exact dvd_sub (dvd_refl _) hd6
  · have h6 : (2 : ℤ) ^ (2 * b + 7) ∣ (2 : ℤ) ^ (2 * b + 6) := by
      rw [show (2 : ℤ) ^ (2 * b + 6) = ((2 : ℤ) ^ (2 * b + 6) - Δ) + Δ by ring]
      exact dvd_add hd7 hc
    have hle : (2 : ℤ) ^ (2 * b + 7) ≤ (2 : ℤ) ^ (2 * b + 6) :=
      Int.le_of_dvd (by positivity) h6
    have hlt : (2 : ℤ) ^ (2 * b + 6) < (2 : ℤ) ^ (2 * b + 7) :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) (by omega)
    linarith

/-- Sharpness of the odd-prime exponent `a + 4` in both odd residue classes modulo `3`:
at `(p, a) = (7, 1)` (`p ≡ 1 (mod 3)`) and at `(p, a) = (5, 2)` (`p ≡ 2 (mod 3)`). -/
theorem sun_supercongruence_odd_sharp :
    ((7 : ℤ) ^ 5 ∣ (sunCubicSum (2 * 7 ^ 1 / 3) - 8 * (7 : ℤ) ^ 1) ∧
      ¬ (7 : ℤ) ^ 6 ∣ (sunCubicSum (2 * 7 ^ 1 / 3) - 8 * (7 : ℤ) ^ 1)) ∧
    ((5 : ℤ) ^ 6 ∣ (sunCubicSum (2 * 5 ^ 2 / 3) - 8 * (5 : ℤ) ^ 2) ∧
      ¬ (5 : ℤ) ^ 7 ∣ (sunCubicSum (2 * 5 ^ 2 / 3) - 8 * (5 : ℤ) ^ 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := sun_supercongruence_odd 7 1 prime_seven (by omega) le_rfl
      (by norm_num)
    exact Int.modEq_iff_dvd.mp h.symm
  · have hev : sunCubicSum (2 * 7 ^ 1 / 3) - 8 * (7 : ℤ) ^ 1 = 32134984 := by
      rw [show 2 * 7 ^ 1 / 3 = 4 by norm_num, sunCubicSum_eq_range]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose]
      norm_num
    rw [hev]; norm_num
  · have h := sun_supercongruence_odd 5 2 Nat.prime_five (by omega) (by omega)
      (by norm_num)
    exact Int.modEq_iff_dvd.mp h.symm
  · rw [show 2 * 5 ^ 2 / 3 = 16 by norm_num, sunCubicSum_eq_range, andersen_factorization 17]
    have hvals : (sunQuotient 17 : ℤ) = 478503774600509620 ∧
        (Nat.choose (2 * 17) 17 : ℤ) = 2333606220 := by
      have step : ∀ n : ℕ, 1 ≤ n → ∀ qn cn : ℤ,
          (sunQuotient n : ℤ) = qn → (Nat.choose (2 * n) n : ℤ) = cn →
          (sunQuotient (n + 1) : ℤ) =
            (4 * (n : ℤ) * qn + (21 * (n : ℤ) + 8) * cn ^ 2) / (8 * (2 * (n : ℤ) + 1)) ∧
          (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) =
            (2 * (2 * (n : ℤ) + 1) * cn) / ((n : ℤ) + 1) := by
        intro n hn qn cn hq hc
        have hr := sunQuotient_recurrence n hn
        have hs := choose_central_step n
        rw [hq, hc] at hr; rw [hc] at hs
        have he1 : 4 * (n : ℤ) * qn + (21 * (n : ℤ) + 8) * cn ^ 2 =
            (8 * (2 * (n : ℤ) + 1)) * (sunQuotient (n + 1) : ℤ) := by linarith
        have he2 : 2 * (2 * (n : ℤ) + 1) * cn =
            ((n : ℤ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) := hs.symm
        rw [he1, he2, Int.mul_ediv_cancel_left _ (by omega),
          Int.mul_ediv_cancel_left _ (by omega)]
        exact ⟨rfl, rfl⟩
      have hq1 : (sunQuotient 1 : ℤ) = 1 := by unfold sunQuotient; norm_num
      have hc1 : (Nat.choose 2 1 : ℤ) = 2 := by norm_num
      rcases step 1 (by omega) 1 2 hq1 hc1 with ⟨s1, d1⟩
      rcases step 2 (by omega) 5 6
        (by rw [show 1 + 1 = 2 from rfl] at s1; norm_num at s1; exact s1)
        (by rw [show 1 + 1 = 2 from rfl] at d1; norm_num at d1; exact d1)
        with ⟨s2, d2⟩
      rcases step 3 (by omega) 46 20
        (by rw [show 2 + 1 = 3 from rfl] at s2; norm_num at s2; exact s2)
        (by rw [show 2 + 1 = 3 from rfl] at d2; norm_num at d2; exact d2)
        with ⟨s3, d3⟩
      rcases step 4 (by omega) 517 70
        (by rw [show 3 + 1 = 4 from rfl] at s3; norm_num at s3; exact s3)
        (by rw [show 3 + 1 = 4 from rfl] at d3; norm_num at d3; exact d3)
        with ⟨s4, d4⟩
      rcases step 5 (by omega) 6376 252
        (by rw [show 4 + 1 = 5 from rfl] at s4; norm_num at s4; exact s4)
        (by rw [show 4 + 1 = 5 from rfl] at d4; norm_num at d4; exact d4)
        with ⟨s5, d5⟩
      rcases step 6 (by omega) 82994 924
        (by rw [show 5 + 1 = 6 from rfl] at s5; norm_num at s5; exact s5)
        (by rw [show 5 + 1 = 6 from rfl] at d5; norm_num at d5; exact d5)
        with ⟨s6, d6⟩
      rcases step 7 (by omega) 1119210 3432
        (by rw [show 6 + 1 = 7 from rfl] at s6; norm_num at s6; exact s6)
        (by rw [show 6 + 1 = 7 from rfl] at d6; norm_num at d6; exact d6)
        with ⟨s7, d7⟩
      rcases step 8 (by omega) 15475205 12870
        (by rw [show 7 + 1 = 8 from rfl] at s7; norm_num at s7; exact s7)
        (by rw [show 7 + 1 = 8 from rfl] at d7; norm_num at d7; exact d7)
        with ⟨s8, d8⟩
      rcases step 9 (by omega) 217994860 48620
        (by rw [show 8 + 1 = 9 from rfl] at s8; norm_num at s8; exact s8)
        (by rw [show 8 + 1 = 9 from rfl] at d8; norm_num at d8; exact d8)
        with ⟨s9, d9⟩
      rcases step 10 (by omega) 3115374880 184756
        (by rw [show 9 + 1 = 10 from rfl] at s9; norm_num at s9; exact s9)
        (by rw [show 9 + 1 = 10 from rfl] at d9; norm_num at d9; exact d9)
        with ⟨s10, d10⟩
      rcases step 11 (by omega) 45035696036 705432
        (by rw [show 10 + 1 = 11 from rfl] at s10; norm_num at s10; exact s10)
        (by rw [show 10 + 1 = 11 from rfl] at d10; norm_num at d10; exact d10)
        with ⟨s11, d11⟩
      rcases step 12 (by omega) 657153097330 2704156
        (by rw [show 11 + 1 = 12 from rfl] at s11; norm_num at s11; exact s11)
        (by rw [show 11 + 1 = 12 from rfl] at d11; norm_num at d11; exact d11)
        with ⟨s12, d12⟩
      rcases step 13 (by omega) 9663914317396 10400600
        (by rw [show 12 + 1 = 13 from rfl] at s12; norm_num at s12; exact s12)
        (by rw [show 12 + 1 = 13 from rfl] at d12; norm_num at d12; exact d12)
        with ⟨s13, d13⟩
      rcases step 14 (by omega) 143050882063262 40116600
        (by rw [show 13 + 1 = 14 from rfl] at s13; norm_num at s13; exact s13)
        (by rw [show 13 + 1 = 14 from rfl] at d13; norm_num at d13; exact d13)
        with ⟨s14, d14⟩
      rcases step 15 (by omega) 2129448324373546 155117520
        (by rw [show 14 + 1 = 15 from rfl] at s14; norm_num at s14; exact s14)
        (by rw [show 14 + 1 = 15 from rfl] at d14; norm_num at d14; exact d14)
        with ⟨s15, d15⟩
      rcases step 16 (by omega) 31853280798384645 601080390
        (by rw [show 15 + 1 = 16 from rfl] at s15; norm_num at s15; exact s15)
        (by rw [show 15 + 1 = 16 from rfl] at d15; norm_num at d15; exact d15)
        with ⟨s16, d16⟩
      rw [show 16 + 1 = 17 from rfl] at s16 d16; norm_num at s16 d16; exact ⟨s16, d16⟩
    rw [hvals.1, hvals.2]
    norm_num

/-! ### Section 5: Symmetric cubic identity, Zeilberger deformation, and `(p - 1) / 3` sum -/

private def cubicWzPoly (n k : ℤ) : ℤ :=
  k - 3 * k ^ 2 + 3 * k ^ 3 - k ^ 4 -
    4 * n + 18 * n * k - 24 * n * k ^ 2 + 10 * n * k ^ 3 -
    24 * n ^ 2 + 60 * n ^ 2 * k - 36 * n ^ 2 * k ^ 2 -
    32 * n ^ 3 + 48 * n ^ 3 * k

private def cubicWzCert (n k : ℕ) : ℚ :=
  if k = 0 then 0
  else (cubicWzPoly (n : ℤ) (k : ℤ) : ℚ) / (2 * (n : ℚ) + 1 - (k : ℚ)) ^ 3 *
    (Nat.choose (2 * n - 1) (k - 1) : ℚ) ^ 3

/-- Symmetric cubic-binomial reduction: for every `n ≥ 1`,
`∑_{k = 0}^{n - 1} (21 * k + 8) * binom(2 * k, k) ^ 3 =
8 * ∑_{s = 0}^{n - 1} (2 * n - 1 - 2 * s) * binom(2 * n - 1, s) ^ 3`. -/
theorem cubic_binomial_sum_identity (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) =
      8 * ∑ s ∈ Finset.range n,
        (2 * (n : ℤ) - 1 - 2 * (s : ℤ)) * (Nat.choose (2 * n - 1) s : ℤ) ^ 3 := by
  let V : ℕ → ℤ := fun m =>
    ∑ s ∈ Finset.range m, (2 * (m : ℤ) - 1 - 2 * (s : ℤ)) * (Nat.choose (2 * m - 1) s : ℤ) ^ 3
  have hstep : ∀ m : ℕ, 1 ≤ m →
      V (m + 1) - V m = (21 * (m : ℤ) + 8) * (Nat.choose (2 * m - 1) (m - 1) : ℤ) ^ 3 := by
    intro m hm
    suffices hq : ((V (m + 1) - V m : ℤ) : ℚ) =
        ((21 * (m : ℤ) + 8) * (Nat.choose (2 * m - 1) (m - 1) : ℤ) ^ 3 : ℚ) by
      exact_mod_cast hq
    have hwz : ∀ s ∈ Finset.range m,
        ((2 * (m : ℚ) + 1 - 2 * (s : ℚ)) * (Nat.choose (2 * m + 1) s : ℚ) ^ 3 -
          (2 * (m : ℚ) - 1 - 2 * (s : ℚ)) * (Nat.choose (2 * m - 1) s : ℚ) ^ 3) =
        cubicWzCert m (s + 1) - cubicWzCert m s := by
      intro s hs
      have hsm : s < m := Finset.mem_range.mp hs
      have hd1 : 2 * (m : ℚ) + 1 - (s : ℚ) ≠ 0 := by
        have : (s : ℚ) < (m : ℚ) := by exact_mod_cast hsm
        have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        linarith
      have hd2 : 2 * (m : ℚ) - (s : ℚ) ≠ 0 := by
        have : (s : ℚ) < (m : ℚ) := by exact_mod_cast hsm
        have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        linarith
      have hup : (Nat.choose (2 * m + 1) s : ℚ) =
          (2 * (m : ℚ) + 1) * (2 * (m : ℚ)) /
            ((2 * (m : ℚ) + 1 - (s : ℚ)) * (2 * (m : ℚ) - (s : ℚ))) *
            (Nat.choose (2 * m - 1) s : ℚ) := by
        have h1 : (2 * m + 1 - s) * Nat.choose (2 * m + 1) s =
            (2 * m + 1) * Nat.choose (2 * m) s := by
          have h := Nat.add_one_mul_choose_eq (2 * m) (2 * m - s)
          rw [show 2 * m - s + 1 = 2 * m + 1 - s by omega] at h
          rw [← Nat.choose_symm (by omega : s ≤ 2 * m + 1),
            ← Nat.choose_symm (by omega : s ≤ 2 * m)]
          linarith
        have h2 : (2 * m - s) * Nat.choose (2 * m) s =
            (2 * m) * Nat.choose (2 * m - 1) s := by
          have h := Nat.add_one_mul_choose_eq (2 * m - 1) (2 * m - 1 - s)
          rw [show 2 * m - 1 + 1 = 2 * m by omega,
            show 2 * m - 1 - s + 1 = 2 * m - s by omega] at h
          rw [← Nat.choose_symm (by omega : s ≤ 2 * m),
            ← Nat.choose_symm (by omega : s ≤ 2 * m - 1)]
          linarith
        have h12 : (2 * m + 1 - s) * (2 * m - s) * Nat.choose (2 * m + 1) s =
            (2 * m + 1) * (2 * m) * Nat.choose (2 * m - 1) s := by
          calc
            (2 * m + 1 - s) * (2 * m - s) * Nat.choose (2 * m + 1) s
                = (2 * m - s) * ((2 * m + 1 - s) * Nat.choose (2 * m + 1) s) := by ring
            _ = (2 * m + 1) * ((2 * m - s) * Nat.choose (2 * m) s) := by rw [h1]; ring
            _ = (2 * m + 1) * (2 * m) * Nat.choose (2 * m - 1) s := by rw [h2]; ring
        have h12q : (2 * (m : ℚ) + 1 - (s : ℚ)) * (2 * (m : ℚ) - (s : ℚ)) *
            (Nat.choose (2 * m + 1) s : ℚ) =
            (2 * (m : ℚ) + 1) * (2 * (m : ℚ)) * (Nat.choose (2 * m - 1) s : ℚ) := by
          have hc1 : ((2 * m + 1 - s : ℕ) : ℚ) = 2 * (m : ℚ) + 1 - (s : ℚ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hc2 : ((2 * m - s : ℕ) : ℚ) = 2 * (m : ℚ) - (s : ℚ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [← hc1, ← hc2]; exact_mod_cast h12
        field_simp
        linarith
      have hc_next : cubicWzCert m (s + 1) =
          (cubicWzPoly (m : ℤ) ((s : ℤ) + 1) : ℚ) / (2 * (m : ℚ) - (s : ℚ)) ^ 3 *
            (Nat.choose (2 * m - 1) s : ℚ) ^ 3 := by
        unfold cubicWzCert
        rw [if_neg (Nat.succ_ne_zero s), Nat.add_sub_cancel]
        push_cast
        rw [show 2 * (m : ℚ) + 1 - ((s : ℚ) + 1) = 2 * (m : ℚ) - (s : ℚ) by ring]
      have hc_curr : cubicWzCert m s =
          (cubicWzPoly (m : ℤ) (s : ℤ) : ℚ) * (s : ℚ) ^ 3 /
            ((2 * (m : ℚ) + 1 - (s : ℚ)) ^ 3 * (2 * (m : ℚ) - (s : ℚ)) ^ 3) *
            (Nat.choose (2 * m - 1) s : ℚ) ^ 3 := by
        rcases Nat.eq_zero_or_pos s with rfl | hs1
        · unfold cubicWzCert; rw [if_pos rfl]; norm_num
        · unfold cubicWzCert
          rw [if_neg (by omega : s ≠ 0)]
          have hlow : (Nat.choose (2 * m - 1) (s - 1) : ℚ) =
              (s : ℚ) / (2 * (m : ℚ) - (s : ℚ)) * (Nat.choose (2 * m - 1) s : ℚ) := by
            have h := Nat.choose_succ_right_eq (2 * m - 1) (s - 1)
            rw [show s - 1 + 1 = s by omega, show 2 * m - 1 - (s - 1) = 2 * m - s by omega] at h
            have hq : (Nat.choose (2 * m - 1) (s - 1) : ℚ) * (2 * (m : ℚ) - (s : ℚ)) =
                (Nat.choose (2 * m - 1) s : ℚ) * (s : ℚ) := by
              have hc : ((2 * m - s : ℕ) : ℚ) = 2 * (m : ℚ) - (s : ℚ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              rw [← hc]; exact_mod_cast h.symm
            field_simp; linarith
          rw [hlow]; field_simp
      rw [hup, hc_next, hc_curr]
      simp only [cubicWzPoly]
      push_cast
      field_simp
      ring
    have htel : ∑ s ∈ Finset.range m, (cubicWzCert m (s + 1) - cubicWzCert m s) =
        cubicWzCert m m := by
      rw [Finset.sum_range_sub (cubicWzCert m) m, show cubicWzCert m 0 = 0 from if_pos rfl,
        sub_zero]
    have hVsplit : ((V (m + 1) - V m : ℤ) : ℚ) =
        (∑ s ∈ Finset.range m,
          ((2 * (m : ℚ) + 1 - 2 * (s : ℚ)) * (Nat.choose (2 * m + 1) s : ℚ) ^ 3 -
            (2 * (m : ℚ) - 1 - 2 * (s : ℚ)) * (Nat.choose (2 * m - 1) s : ℚ) ^ 3)) +
        (Nat.choose (2 * m + 1) m : ℚ) ^ 3 := by
      simp only [V, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      rw [Finset.sum_range_succ]
      push_cast
      simp only [show 2 * ((m : ℚ) + 1) - 1 = 2 * (m : ℚ) + 1 by ring, Finset.sum_sub_distrib]
      ring
    rw [hVsplit, Finset.sum_congr rfl hwz, htel]
    unfold cubicWzCert
    rw [if_neg (by omega : m ≠ 0)]
    have hcm : (Nat.choose (2 * m + 1) m : ℚ) =
        2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * (Nat.choose (2 * m - 1) (m - 1) : ℚ) := by
      have h1 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
        have h' := Nat.add_one_mul_choose_eq (2 * m) m
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1),
          show 2 * m + 1 - m = m + 1 by omega]
        linarith
      rw [choose_two_mul_eq_two_mul m hm] at h1
      have h1q : ((m : ℚ) + 1) * (Nat.choose (2 * m + 1) m : ℚ) =
          2 * (2 * (m : ℚ) + 1) * (Nat.choose (2 * m - 1) (m - 1) : ℚ) := by
        have : ((m : ℚ) + 1) * (Nat.choose (2 * m + 1) m : ℚ) =
            (2 * (m : ℚ) + 1) * (2 * (Nat.choose (2 * m - 1) (m - 1) : ℚ)) := by
          exact_mod_cast h1
        linarith
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp; linarith
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [hcm, show 2 * (m : ℚ) + 1 - (m : ℚ) = (m : ℚ) + 1 by ring]
    simp only [cubicWzPoly]
    push_cast
    field_simp
    ring
  change _ = 8 * V n
  rcases n with _ | k
  · omega
  clear hn
  induction k with
  | zero =>
    simp only [V, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
      Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Nat.cast_one]
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hs := hstep (m + 1) (by omega)
    have hc : (Nat.choose (2 * (m + 1)) (m + 1) : ℤ) =
        2 * (Nat.choose (2 * (m + 1) - 1) m : ℤ) := by
      exact_mod_cast choose_two_mul_eq_two_mul (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hs
    rw [hc]
    linarith

/-- Polynomial version of `ratBinom`: `(ratBinomPoly k).eval y = ratBinom y k`. -/
private noncomputable def ratBinomPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
    ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))

private lemma ratBinomPoly_eval (k : ℕ) (y : ℚ) :
    (ratBinomPoly k).eval y = ratBinom y k := by
  simp only [ratBinomPoly, ratBinom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv, mul_comm]

private lemma ratBinomPoly_natDegree (k : ℕ) : (ratBinomPoly k).natDegree = k := by
  unfold ratBinomPoly
  have hc : ((Nat.factorial k : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_prod _ (fun j : ℕ => Polynomial.X - Polynomial.C (j : ℚ))
      (fun j _ => (Polynomial.monic_X_sub_C (j : ℚ)).ne_zero)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

private lemma ratBinomPoly_leadingCoeff (k : ℕ) :
    (ratBinomPoly k).leadingCoeff = ((Nat.factorial k : ℚ)⁻¹) := by
  unfold ratBinomPoly
  have hmon : (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (j : ℚ)
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

private lemma X_dvd_ratBinomPoly_comp_add (L s : ℕ) (hs : L < s) :
    Polynomial.X ∣ (ratBinomPoly s).comp (Polynomial.X + Polynomial.C (L : ℚ)) := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, ratBinomPoly_eval,
    ratBinom_natCast, Nat.choose_eq_zero_of_lt hs, Nat.cast_zero]

/-- Triple-root congruence `∑_{s = 0}^L (L + X - 2*s) * binom(L + X, s)^3 ≡ (-1)^L * X (mod X^3)`
in `ℚ[X]`, proved by the 4-character WZ certificate `W(y, k) = (3 * y + 2) * binom(y, k - 1)^3`. -/
private lemma cubic_sum_mod_X_cube (L : ℕ) :
    Polynomial.X ^ 3 ∣
      ((∑ s ∈ Finset.range (L + 1),
        (Polynomial.X + Polynomial.C ((L : ℚ) - 2 * (s : ℚ))) *
          ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (L : ℚ))) ^ 3) -
        Polynomial.C ((-1 : ℚ) ^ L) * Polynomial.X) := by
  let S : ℕ → Polynomial ℚ := fun n =>
    ∑ s ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C ((n : ℚ) - 2 * (s : ℚ))) *
        ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (n : ℚ))) ^ 3
  -- Pointwise 4-character WZ identity over `ℚ`.
  have hwz_pt : ∀ (y : ℚ) (s : ℕ),
      let h : ℚ → ℤ → ℚ := fun u k =>
        if k < 0 then 0 else (u - 2 * (k : ℚ)) * ratBinom u k.toNat ^ 3
      let W : ℚ → ℕ → ℚ := fun u k =>
        if k = 0 then 0 else (3 * u + 2) * ratBinom u (k - 1) ^ 3
      2 * h (y + 1) (s : ℤ) + h y (s : ℤ) + h y ((s : ℤ) - 1) = W y (s + 1) - W y s := by
    intro y s h W
    dsimp only [h, W]
    rcases s with _ | k
    · norm_num [ratBinom_zero]; ring
    · have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hup : ratBinom (y + 1) (k + 1) =
          (y + 1) / ((k : ℚ) + 1) * ratBinom y k := by
        unfold ratBinom
        rw [Finset.prod_range_succ', Nat.factorial_succ]
        push_cast
        have hcongr : (∏ j ∈ Finset.range k, (y + 1 - ((j : ℚ) + 1))) =
            ∏ j ∈ Finset.range k, (y - (j : ℚ)) :=
          Finset.prod_congr rfl fun _ _ => by ring
        rw [hcongr]
        have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp; ring
      have hcur : ratBinom y (k + 1) = (y - (k : ℚ)) / ((k : ℚ) + 1) * ratBinom y k := by
        rw [ratBinom_succ]; ring
      rw [if_neg (by omega), if_neg (by omega),
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      simp only [Int.toNat_natCast, Nat.add_sub_cancel]
      rw [hup, hcur]
      push_cast
      field_simp
      ring
  have hsum_pt : ∀ (n : ℕ) (x : ℚ),
      2 * (S (n + 1)).eval x + 2 * (S n).eval x =
        (2 * x + 4 * (n : ℚ) + 4) * ratBinom (x + (n : ℚ)) (n + 1) ^ 3 := by
    intro n x
    set y : ℚ := x + (n : ℚ)
    have htel : ∑ s ∈ Finset.range (n + 2),
        ((if s + 1 = 0 then (0 : ℚ) else (3 * y + 2) * ratBinom y s ^ 3) -
          (if s = 0 then (0 : ℚ) else (3 * y + 2) * ratBinom y (s - 1) ^ 3)) =
        (3 * y + 2) * ratBinom y (n + 1) ^ 3 := by
      have h := Finset.sum_range_sub
        (fun k : ℕ => if k = 0 then (0 : ℚ) else (3 * y + 2) * ratBinom y (k - 1) ^ 3) (n + 2)
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      exact h
    have hlhs : ∑ s ∈ Finset.range (n + 2),
        (2 * ((y + 1 - 2 * (s : ℚ)) * ratBinom (y + 1) s ^ 3) +
          (y - 2 * (s : ℚ)) * ratBinom y s ^ 3 +
          (if ((s : ℤ) - 1) < 0 then 0
            else (y - 2 * (((s : ℤ) - 1 : ℤ) : ℚ)) * ratBinom y ((s : ℤ) - 1).toNat ^ 3)) =
        (3 * y + 2) * ratBinom y (n + 1) ^ 3 := by
      rw [← htel]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hw := hwz_pt y s
      dsimp only at hw
      rwa [if_neg (not_lt.mpr (Int.natCast_nonneg s)), Int.toNat_natCast,
        Nat.add_sub_cancel] at hw
    have hs1 : ∑ s ∈ Finset.range (n + 2),
        (y + 1 - 2 * (s : ℚ)) * ratBinom (y + 1) s ^ 3 = (S (n + 1)).eval x := by
      simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp,
        ratBinomPoly_eval, y]
      refine Finset.sum_congr rfl fun s _ => by push_cast; ring_nf
    have hs2 : ∑ s ∈ Finset.range (n + 2), (y - 2 * (s : ℚ)) * ratBinom y s ^ 3 =
        (S n).eval x + (y - 2 * ((n : ℚ) + 1)) * ratBinom y (n + 1) ^ 3 := by
      rw [Finset.sum_range_succ]
      congr 1
      · simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp,
          ratBinomPoly_eval, y]
        exact Finset.sum_congr rfl fun s _ => by ring_nf
      · push_cast; rfl
    have hs3 : ∑ s ∈ Finset.range (n + 2),
        (if ((s : ℤ) - 1) < 0 then (0 : ℚ)
          else (y - 2 * (((s : ℤ) - 1 : ℤ) : ℚ)) * ratBinom y ((s : ℤ) - 1).toNat ^ 3) =
        (S n).eval x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_sub, show (-1 : ℤ) < 0 by omega, ↓reduceIte, add_zero,
        S, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp,
        ratBinomPoly_eval, y]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega,
        if_neg (not_lt.mpr (Int.natCast_nonneg s)), Int.toNat_natCast]
      push_cast; ring_nf
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hlhs
    rw [hs1, hs2, hs3] at hlhs
    change 2 * (S (n + 1)).eval x +
        ((S n).eval x + (x + (n : ℚ) - 2 * ((n : ℚ) + 1)) * ratBinom (x + (n : ℚ)) (n + 1) ^ 3) +
        (S n).eval x = (3 * (x + (n : ℚ)) + 2) * ratBinom (x + (n : ℚ)) (n + 1) ^ 3 at hlhs
    linear_combination hlhs
  have hpoly_step : ∀ n : ℕ,
      Polynomial.C 2 * (S (n + 1) + S n) =
        (Polynomial.C 2 * Polynomial.X + Polynomial.C (4 * (n : ℚ) + 4)) *
          ((ratBinomPoly (n + 1)).comp (Polynomial.X + Polynomial.C (n : ℚ))) ^ 3 := by
    intro n
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_comp, ratBinomPoly_eval]
    have := hsum_pt n x
    linarith
  change Polynomial.X ^ 3 ∣ (S L - Polynomial.C ((-1 : ℚ) ^ L) * Polynomial.X)
  induction L with
  | zero =>
    have h0 : S 0 - Polynomial.C ((-1 : ℚ) ^ 0) * Polynomial.X = 0 := by
      apply Polynomial.funext; intro x
      have hS0 : (S 0).eval x = x := by
        simp only [S, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
          sub_zero, Polynomial.C_0, add_zero, Polynomial.comp_X, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_pow, ratBinomPoly_eval, ratBinom_zero, one_pow,
          mul_one]
      simp only [Polynomial.eval_sub, hS0, pow_zero, Polynomial.C_1, one_mul, Polynomial.eval_X,
        sub_self, Polynomial.eval_zero]
    rw [h0]; exact dvd_zero _
  | succ n ih =>
    have hX3 : Polynomial.X ^ 3 ∣ Polynomial.C 2 * (S (n + 1) + S n) := by
      rw [hpoly_step n]
      exact dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (X_dvd_ratBinomPoly_comp_add n (n + 1) (Nat.lt_succ_self n)) 3) _
    have hsum_dvd : Polynomial.X ^ 3 ∣ (S (n + 1) + S n) := by
      rcases hX3 with ⟨Q, hQ⟩
      refine ⟨Polynomial.C (2⁻¹ : ℚ) * Q, ?_⟩
      calc
        S (n + 1) + S n = Polynomial.C (2⁻¹ : ℚ) * (Polynomial.C 2 * (S (n + 1) + S n)) := by
          rw [← mul_assoc, ← Polynomial.C_mul]; norm_num
        _ = Polynomial.X ^ 3 * (Polynomial.C (2⁻¹ : ℚ) * Q) := by rw [hQ]; ring
    have hr : S (n + 1) - Polynomial.C ((-1 : ℚ) ^ (n + 1)) * Polynomial.X =
        (S (n + 1) + S n) - (S n - Polynomial.C ((-1 : ℚ) ^ n) * Polynomial.X) := by
      rw [pow_succ, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]; ring
    rw [hr]
    exact dvd_sub hsum_dvd ih

/-- Polynomial `zeilbergerPoly M` representing `F_M(X) = ∑_{s = 0}^{2*M} (X + M - 2*s) *
binom(X + M, s)^3`. -/
private noncomputable def zeilbergerPoly (M : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range (2 * M + 1),
    (Polynomial.X + Polynomial.C ((M : ℚ) - 2 * (s : ℚ))) *
      ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (M : ℚ))) ^ 3

private lemma zeilbergerPoly_eval (M : ℕ) (x : ℚ) :
    (zeilbergerPoly M).eval x =
      ∑ s ∈ Finset.Icc 0 (2 * M),
        (x + (M : ℚ) - 2 * (s : ℚ)) * ratBinom (x + (M : ℚ)) s ^ 3 := by
  rw [← Nat.range_succ_eq_Icc_zero]
  simp only [zeilbergerPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp,
    ratBinomPoly_eval]
  exact Finset.sum_congr rfl fun s _ => by ring_nf

private lemma zeilbergerPoly_term_deg (M s : ℕ) :
    ((Polynomial.X + Polynomial.C ((M : ℚ) - 2 * (s : ℚ))) *
      ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (M : ℚ))) ^ 3).natDegree =
      3 * s + 1 := by
  have hcomp_deg : ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (M : ℚ))).natDegree = s := by
    rw [Polynomial.natDegree_comp, ratBinomPoly_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  have hcomp_nz : (ratBinomPoly s).comp (Polynomial.X + Polynomial.C (M : ℚ)) ≠ 0 := by
    intro h0
    have hl := Polynomial.leadingCoeff_comp
      (p := ratBinomPoly s) (q := Polynomial.X + Polynomial.C (M : ℚ))
      (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
    rw [h0, Polynomial.leadingCoeff_zero, ratBinomPoly_leadingCoeff,
      (Polynomial.monic_X_add_C (M : ℚ)).leadingCoeff, one_pow, mul_one] at hl
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)) hl.symm
  have hlin_nz : Polynomial.X + Polynomial.C ((M : ℚ) - 2 * (s : ℚ)) ≠ 0 :=
    (Polynomial.monic_X_add_C _).ne_zero
  rw [Polynomial.natDegree_mul hlin_nz (pow_ne_zero 3 hcomp_nz), Polynomial.natDegree_X_add_C,
    Polynomial.natDegree_pow, hcomp_deg]
  ring

private lemma zeilbergerPoly_natDegree_le (M : ℕ) :
    (zeilbergerPoly M).natDegree ≤ 6 * M + 1 := by
  unfold zeilbergerPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [zeilbergerPoly_term_deg]
  have := Finset.mem_range.mp hs
  omega

private lemma zeilbergerPoly_shift_mod (M : ℕ) (j : ℤ) (hj : j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3 ∣
      (Polynomial.C ((-1 : ℚ) ^ M) * zeilbergerPoly M -
        Polynomial.C ((-1 : ℚ) ^ (j.natAbs)) * (Polynomial.X - Polynomial.C (j : ℚ))) := by
  rw [Finset.mem_Icc] at hj
  set L : ℕ := ((M : ℤ) + j).toNat
  have hLj : (L : ℚ) = (M : ℚ) + (j : ℚ) := by
    have : (L : ℤ) = (M : ℤ) + j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hL_le : L ≤ 2 * M := by omega
  have hsign : (-1 : ℚ) ^ M * (-1 : ℚ) ^ L = (-1 : ℚ) ^ j.natAbs := by
    have heven : Even (M + L + j.natAbs) := by
      have : (M : ℤ) + (L : ℤ) = 2 * (M : ℤ) + j := by omega
      rcases le_or_gt 0 j with hj0 | hjn
      · have hja : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj0
        exact ⟨M + j.natAbs, by omega⟩
      · have hja : (j.natAbs : ℤ) = -j := Int.ofNat_natAbs_of_nonpos (le_of_lt hjn)
        exact ⟨M, by omega⟩
    have h1 : (-1 : ℚ) ^ M * (-1 : ℚ) ^ L * (-1 : ℚ) ^ j.natAbs = 1 := by
      rw [← pow_add, ← pow_add, heven.neg_one_pow]
    have h2 : (-1 : ℚ) ^ j.natAbs * (-1 : ℚ) ^ j.natAbs = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℚ) ^ M * (-1 : ℚ) ^ L
          = ((-1 : ℚ) ^ M * (-1 : ℚ) ^ L * (-1 : ℚ) ^ j.natAbs) * (-1 : ℚ) ^ j.natAbs := by
            rw [mul_assoc, h2, mul_one]
      _ = (-1 : ℚ) ^ j.natAbs := by rw [h1, one_mul]
  -- Shift `X ↦ X + j`: `X^3 ∣ P.comp (X + C j)` implies `(X - C j)^3 ∣ P`.
  suffices hshift : Polynomial.X ^ 3 ∣
      ((zeilbergerPoly M).comp (Polynomial.X + Polynomial.C (j : ℚ)) -
        Polynomial.C ((-1 : ℚ) ^ L) * Polynomial.X) by
    rcases hshift with ⟨Q, hQ⟩
    refine ⟨Polynomial.C ((-1 : ℚ) ^ M) * Q.comp (Polynomial.X - Polynomial.C (j : ℚ)), ?_⟩
    have hsub := congrArg (fun P : Polynomial ℚ =>
      Polynomial.C ((-1 : ℚ) ^ M) * P.comp (Polynomial.X - Polynomial.C (j : ℚ))) hQ
    simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X,
      Polynomial.mul_comp, Polynomial.pow_comp] at hsub
    have hlin : Polynomial.C ((-1 : ℚ) ^ M) * zeilbergerPoly M -
        Polynomial.C ((-1 : ℚ) ^ j.natAbs) * (Polynomial.X - Polynomial.C (j : ℚ)) =
        Polynomial.C ((-1 : ℚ) ^ M) *
          (zeilbergerPoly M - Polynomial.C ((-1 : ℚ) ^ L) *
            (Polynomial.X - Polynomial.C (j : ℚ))) := by
      simp only [mul_sub, ← mul_assoc, ← Polynomial.C_mul, hsign]
    rw [hlin, hsub]; ring
  have hcomp : (zeilbergerPoly M).comp (Polynomial.X + Polynomial.C (j : ℚ)) =
      ∑ s ∈ Finset.range (2 * M + 1),
        (Polynomial.X + Polynomial.C ((L : ℚ) - 2 * (s : ℚ))) *
          ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (L : ℚ))) ^ 3 := by
    simp only [zeilbergerPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.comp_assoc]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : Polynomial.X + Polynomial.C (j : ℚ) + Polynomial.C ((M : ℚ) - 2 * (s : ℚ)) =
        Polynomial.X + Polynomial.C ((L : ℚ) - 2 * (s : ℚ)) := by
      rw [add_assoc, ← Polynomial.C_add, hLj]; congr 2; ring
    have h2 : Polynomial.X + Polynomial.C (j : ℚ) + Polynomial.C (M : ℚ) =
        Polynomial.X + Polynomial.C (L : ℚ) := by
      rw [add_assoc, ← Polynomial.C_add, hLj, add_comm (j : ℚ)]
    rw [h1, h2]
  rw [hcomp]
  have hsplit : 2 * M + 1 = (L + 1) + (2 * M - L) := by omega
  rw [hsplit, Finset.sum_range_add, add_sub_right_comm]
  refine dvd_add (cubic_sum_mod_X_cube L) (Finset.dvd_sum fun t _ => ?_)
  exact dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd (X_dvd_ratBinomPoly_comp_add L (L + 1 + t) (by omega)) 3) _

private lemma prod_X_sub_cube_dvd {P : Polynomial ℚ} (S : Finset ℤ)
    (hdvd : ∀ j ∈ S, (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3 ∣ P) :
    (∏ j ∈ S, (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3) ∣ P := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one_dvd P
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C (a : ℚ)) ^ 3)
        (∏ j ∈ S, (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3) := by
      refine IsCoprime.prod_right fun j hj => (IsCoprime.pow ?_)
      have hne : (a : ℚ) ≠ (j : ℚ) := fun h => ha ((Int.cast_injective h) ▸ hj)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih fun j hj => hdvd j (Finset.mem_insert_of_mem hj))

private lemma zeilbergerPoly_odd (M : ℕ) :
    (zeilbergerPoly M).comp (-Polynomial.X) = -zeilbergerPoly M := by
  set G : Polynomial ℚ :=
    Polynomial.C ((-1 : ℚ) ^ M) * ((zeilbergerPoly M).comp (-Polynomial.X) + zeilbergerPoly M)
  have hG_dvd : (∏ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3) ∣ G := by
    refine prod_X_sub_cube_dvd _ fun j hj => ?_
    have h1 := zeilbergerPoly_shift_mod M j hj
    have hnj : -j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by rw [Finset.mem_Icc] at hj ⊢; omega
    have h2 := zeilbergerPoly_shift_mod M (-j) hnj
    rcases h2 with ⟨Q, hQ⟩
    have h2' : (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3 ∣
        (Polynomial.C ((-1 : ℚ) ^ M) * (zeilbergerPoly M).comp (-Polynomial.X) +
          Polynomial.C ((-1 : ℚ) ^ j.natAbs) * (Polynomial.X - Polynomial.C (j : ℚ))) := by
      refine ⟨-Q.comp (-Polynomial.X), ?_⟩
      have hc := congrArg (fun P : Polynomial ℚ => P.comp (-Polynomial.X)) hQ
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Int.cast_neg, Int.natAbs_neg] at hc
      have hlin : -Polynomial.X - Polynomial.C (-(j : ℚ)) =
          -(Polynomial.X - Polynomial.C (j : ℚ)) := by rw [Polynomial.C_neg]; ring
      rw [hlin] at hc
      calc
        Polynomial.C ((-1 : ℚ) ^ M) * (zeilbergerPoly M).comp (-Polynomial.X) +
            Polynomial.C ((-1 : ℚ) ^ j.natAbs) * (Polynomial.X - Polynomial.C (j : ℚ))
            = Polynomial.C ((-1 : ℚ) ^ M) * (zeilbergerPoly M).comp (-Polynomial.X) -
                Polynomial.C ((-1 : ℚ) ^ j.natAbs) * (-(Polynomial.X - Polynomial.C (j : ℚ))) := by
              ring
        _ = (-(Polynomial.X - Polynomial.C (j : ℚ))) ^ 3 * Q.comp (-Polynomial.X) := hc
        _ = (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3 * (-Q.comp (-Polynomial.X)) := by ring
    simpa only [G, show (Polynomial.C ((-1 : ℚ) ^ M) * (zeilbergerPoly M).comp (-Polynomial.X) +
        Polynomial.C ((-1 : ℚ) ^ j.natAbs) * (Polynomial.X - Polynomial.C (j : ℚ))) +
      (Polynomial.C ((-1 : ℚ) ^ M) * zeilbergerPoly M -
        Polynomial.C ((-1 : ℚ) ^ j.natAbs) * (Polynomial.X - Polynomial.C (j : ℚ))) =
      Polynomial.C ((-1 : ℚ) ^ M) * ((zeilbergerPoly M).comp (-Polynomial.X) + zeilbergerPoly M)
      by ring] using dvd_add h2' h1
  have hG0 : G = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hG_dvd hne
    have hdegB : (∏ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3).natDegree = 6 * M + 3 := by
      rw [Polynomial.natDegree_prod _ (fun j : ℤ => (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3)
        (fun j _ => ((Polynomial.monic_X_sub_C (j : ℚ)).pow 3).ne_zero)]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Finset.sum_const, Int.card_Icc, smul_eq_mul]
      omega
    have hdegG : G.natDegree ≤ 6 * M + 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ (zeilbergerPoly_natDegree_le M)))
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      exact zeilbergerPoly_natDegree_le M
    omega
  have hsum0 : (zeilbergerPoly M).comp (-Polynomial.X) + zeilbergerPoly M = 0 := by
    have hc : (-1 : ℚ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
    exact (mul_eq_zero.mp hG0).resolve_left (mt (congrArg (Polynomial.eval 0)) (by
      simp only [Polynomial.eval_C, Polynomial.eval_zero]; exact hc))
  exact eq_neg_of_add_eq_zero_left hsum0

/-- Exact one-parameter polynomial deformation of Doron Zeilberger's and
Tewodros Amdeberhan--Doron Zeilberger's `ζ(2)` series: for every `M : ℕ` and `x : ℚ`,
`(-1)^M * ∑_{s = 0}^{2*M} (x + M - 2*s) * binom(x + M, s)^3 =
x - x^3 * ∑_{k = 1}^M ((21*k - 8) - 6*x^2/k + x^4/k^3) / (k^3 * C(2*k, k)^3) *
∏_{j = 1}^{k - 1} (1 - x^2 / j^2)^3`. -/
theorem zeilberger_polynomial_deformation (M : ℕ) (x : ℚ) :
    (-1 : ℚ) ^ M *
        (∑ s ∈ Finset.Icc 0 (2 * M),
          (x + (M : ℚ) - 2 * (s : ℚ)) * ratBinom (x + (M : ℚ)) s ^ 3) =
      x - x ^ 3 * ∑ k ∈ Finset.Icc 1 M,
        ((21 * (k : ℚ) - 8) - 6 * x ^ 2 / (k : ℚ) + x ^ 4 / (k : ℚ) ^ 3) /
          ((k : ℚ) ^ 3 * (Nat.choose (2 * k) k : ℚ) ^ 3) *
          ∏ j ∈ Finset.Icc 1 (k - 1), (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3 := by
  rw [← zeilbergerPoly_eval]
  induction M with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [pow_zero, one_mul, zeilbergerPoly_eval, mul_zero, Finset.Icc_self,
      Finset.sum_singleton, Nat.cast_zero, add_zero, sub_zero, ratBinom_zero, one_pow, mul_one,
      hemp, Finset.sum_empty, sub_zero]
  | succ m ih =>
    set K : ℕ := m + 1
    have hK1 : 1 ≤ K := Nat.succ_pos m
    have hIcc : Finset.Icc 1 K = insert K (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, K]; omega
    have hnm : K ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc, K]; omega
    rw [hIcc, Finset.sum_insert hnm, add_comm, mul_add, sub_add_eq_sub_sub, ← ih]
    suffices hstep : (-1 : ℚ) ^ K * (zeilbergerPoly K).eval x -
        (-1 : ℚ) ^ m * (zeilbergerPoly m).eval x =
        -(x ^ 3 * (((21 * (K : ℚ) - 8) - 6 * x ^ 2 / (K : ℚ) + x ^ 4 / (K : ℚ) ^ 3) /
          ((K : ℚ) ^ 3 * (Nat.choose (2 * K) K : ℚ) ^ 3) *
          ∏ j ∈ Finset.Icc 1 m, (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3)) by
      rw [Nat.add_sub_cancel]; linarith
    -- Polynomial difference `D` is odd of degree `≤ 6*K + 1` and divisible by `B` (deg `6*K - 3`).
    set D : Polynomial ℚ := Polynomial.C ((-1 : ℚ) ^ K) * zeilbergerPoly K -
      Polynomial.C ((-1 : ℚ) ^ m) * zeilbergerPoly m
    set B : Polynomial ℚ :=
      ∏ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3
    have hB_dvd : B ∣ D := by
      refine prod_X_sub_cube_dvd _ fun j hj => ?_
      have hjK : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        rw [Finset.mem_Icc] at hj ⊢; simp only [K]; omega
      simpa only [D, sub_sub_sub_cancel_right] using
        dvd_sub (zeilbergerPoly_shift_mod K j hjK) (zeilbergerPoly_shift_mod m j hj)
    rcases hB_dvd with ⟨Q, hDQ⟩
    have hB_monic : B.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C (j : ℚ)).pow 3
    have hB_deg : B.natDegree = 6 * m + 3 := by
      rw [Polynomial.natDegree_prod _ (fun j : ℤ => (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3)
        (fun j _ => ((Polynomial.monic_X_sub_C (j : ℚ)).pow 3).ne_zero)]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Finset.sum_const, Int.card_Icc, smul_eq_mul]
      omega
    have hB_eq : B = Polynomial.X ^ 3 *
        ∏ j ∈ Finset.Icc 1 m, (Polynomial.X ^ 2 - Polynomial.C ((j : ℚ) ^ 2)) ^ 3 := by
      have hpart : ∀ n : ℕ,
          (∏ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (Polynomial.X - Polynomial.C (j : ℚ)) ^ 3) =
          Polynomial.X ^ 3 *
            ∏ j ∈ Finset.Icc 1 n, (Polynomial.X ^ 2 - Polynomial.C ((j : ℚ) ^ 2)) ^ 3 := by
        intro n
        induction n with
        | zero =>
          have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
          simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.prod_singleton, Int.cast_zero,
            Polynomial.C_0, sub_zero, hemp, Finset.prod_empty, mul_one]
        | succ t iht =>
          have hu : Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ) =
              insert ((t + 1 : ℕ) : ℤ) (insert (-((t + 1 : ℕ) : ℤ))
                (Finset.Icc (-(t : ℤ)) (t : ℤ))) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn1 : ((t + 1 : ℕ) : ℤ) ∉ insert (-((t + 1 : ℕ) : ℤ))
              (Finset.Icc (-(t : ℤ)) (t : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hn2 : (-((t + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(t : ℤ)) (t : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          have hu2 : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn3 : t + 1 ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
          rw [hu, Finset.prod_insert hn1, Finset.prod_insert hn2, iht, hu2, Finset.prod_insert hn3]
          simp only [Int.cast_neg, Int.cast_natCast, Polynomial.C_neg, Polynomial.C_pow]
          ring
      exact hpart m
    have hB_odd : B.comp (-Polynomial.X) = -B := by
      rw [hB_eq]
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.prod_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, neg_sq]
      ring
    have hD_odd : D.comp (-Polynomial.X) = -D := by
      simp only [D, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        zeilbergerPoly_odd]
      ring
    have hQ_even : Q.comp (-Polynomial.X) = Q := by
      have hc := congrArg (fun P : Polynomial ℚ => P.comp (-Polynomial.X)) hDQ
      rw [hD_odd, Polynomial.mul_comp, hB_odd, hDQ] at hc
      have hmul : B * (Q.comp (-Polynomial.X) - Q) = 0 := by
        calc
          B * (Q.comp (-Polynomial.X) - Q) = -((-B) * Q.comp (-Polynomial.X) - (-(B * Q))) := by
            ring
          _ = 0 := by rw [← hc, sub_self, neg_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB_monic.ne_zero)
    -- Split `D = topTerm + lowPart` with `lowPart.natDegree ≤ 6*K - 2`.
    set topTerm : Polynomial ℚ := Polynomial.C ((-1 : ℚ) ^ K) *
      ((Polynomial.X + Polynomial.C ((K : ℚ) - 2 * ((2 * K : ℕ) : ℚ))) *
        ((ratBinomPoly (2 * K)).comp (Polynomial.X + Polynomial.C (K : ℚ))) ^ 3)
    have htop_eq : topTerm = Polynomial.C ((-1 : ℚ) ^ K * ((Nat.factorial (2 * K) : ℚ)⁻¹) ^ 3) *
        (B * ((Polynomial.X - Polynomial.C (3 * (K : ℚ))) *
          (Polynomial.X + Polynomial.C (K : ℚ)) ^ 3)) := by
      have hprod : ((ratBinomPoly (2 * K)).comp (Polynomial.X + Polynomial.C (K : ℚ))) =
          Polynomial.C ((Nat.factorial (2 * K) : ℚ)⁻¹) *
            ((Polynomial.X + Polynomial.C (K : ℚ)) *
              ∏ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (Polynomial.X - Polynomial.C (j : ℚ))) := by
        simp only [ratBinomPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
          Polynomial.sub_comp, Polynomial.X_comp]
        congr 1
        conv_lhs => rw [show 2 * K = (2 * K - 1) + 1 by omega, Finset.prod_range_succ']
        simp only [Nat.cast_zero, Polynomial.C_0, sub_zero]
        rw [mul_comm _ (Polynomial.X + Polynomial.C (K : ℚ))]
        congr 1
        refine Finset.prod_bij (fun r _ => (r : ℤ) - (m : ℤ)) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; simp only [K] at hr; omega
        · intro r1 _ r2 _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨(j + (m : ℤ)).toNat, Finset.mem_range.mpr (by simp only [K]; omega), by omega⟩
        · intro r _
          have harg : (K : ℚ) - (((r + 1 : ℕ) : ℚ)) = -((((r : ℤ) - (m : ℤ)) : ℚ)) := by
            simp only [K]; push_cast; ring
          rw [sub_eq_add_neg (Polynomial.X + Polynomial.C (K : ℚ)), add_assoc,
            ← Polynomial.C_neg, ← Polynomial.C_add, ← sub_eq_add_neg (K : ℚ), harg,
            Polynomial.C_neg, ← sub_eq_add_neg, Int.cast_sub]
      simp only [topTerm, hprod, B, Finset.prod_pow]
      have hlin : Polynomial.X + Polynomial.C ((K : ℚ) - 2 * ((2 * K : ℕ) : ℚ)) =
          Polynomial.X - Polynomial.C (3 * (K : ℚ)) := by
        push_cast; simp only [sub_eq_add_neg,
          ← Polynomial.C_neg]
        congr 2; ring
      rw [hlin]
      simp only [Polynomial.C_mul, Polynomial.C_pow, mul_pow]
      ring
    have hlow_deg : (D - topTerm).natDegree ≤ 6 * m + 4 := by
      have hDsub : D - topTerm =
          Polynomial.C ((-1 : ℚ) ^ K) *
            (∑ s ∈ Finset.range (2 * K),
              (Polynomial.X + Polynomial.C ((K : ℚ) - 2 * (s : ℚ))) *
                ((ratBinomPoly s).comp (Polynomial.X + Polynomial.C (K : ℚ))) ^ 3) -
          Polynomial.C ((-1 : ℚ) ^ m) * zeilbergerPoly m := by
        simp only [D, zeilbergerPoly, topTerm]
        rw [Finset.sum_range_succ, mul_add]
        ring
      rw [hDsub]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_)
        rw [zeilbergerPoly_term_deg]
        have := Finset.mem_range.mp hs
        simp only [K] at this ⊢; omega
      · refine (Polynomial.natDegree_C_mul_le _ _).trans
          ((zeilbergerPoly_natDegree_le m).trans (by omega))
    -- Thus `Q` has degree `≤ 4` and is even, so `Q = C c0 + C c2 * X^2 + C c4 * X^4`.
    have hD_deg : D.natDegree ≤ 6 * m + 7 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((zeilbergerPoly_natDegree_le K).trans (by simp only [K]; omega))
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((zeilbergerPoly_natDegree_le m).trans (by omega))
    have hQ_deg : Q.natDegree ≤ 4 := by
      by_cases hQ0 : Q = 0
      · simp only [hQ0, Polynomial.natDegree_zero, Nat.zero_le]
      · have := Polynomial.natDegree_mul hB_monic.ne_zero hQ0
        rw [← hDQ, hB_deg] at this; omega
    have hQ_odd_coeff : ∀ r : ℕ, Odd r → Q.coeff r = 0 := by
      intro r hr
      have hc := congrArg (fun P : Polynomial ℚ => P.coeff r) hQ_even
      have hneg : (Q.comp (-Polynomial.X)).coeff r = (-1 : ℚ) ^ r * Q.coeff r := by
        have hgen : ∀ P : Polynomial ℚ,
            (P.comp (-Polynomial.X)).coeff r = (-1 : ℚ) ^ r * P.coeff r := fun P => by
          refine Polynomial.induction_on' P (fun p1 p2 h1 h2 => ?_) (fun d a => ?_)
          · simp only [Polynomial.add_comp, Polynomial.coeff_add, h1, h2, mul_add]
          · rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp,
              show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by
                simp only [Polynomial.C_neg, Polynomial.C_1, neg_one_mul],
              mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
              Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
            split_ifs with hdr
            · subst hdr; ring
            · ring
        exact hgen Q
      rw [hneg, hr.neg_one_pow, neg_one_mul] at hc
      linarith
    set c0 : ℚ := Q.coeff 0
    set c2 : ℚ := Q.coeff 2
    set c4 : ℚ := Q.coeff 4
    have hQ_form : Q = Polynomial.C c0 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c4 * Polynomial.X ^ 4 := by
      ext r
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
      by_cases hr4 : r ≤ 4
      · interval_cases r
        · simp only [c0, ↓reduceIte, OfNat.zero_ne_ofNat, add_zero]
        · simp only [one_ne_zero, ↓reduceIte, OfNat.one_ne_ofNat, add_zero]
          exact hQ_odd_coeff 1 odd_one
        · simp only [c2, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add,
            show (2 : ℕ) ≠ 4 by omega, add_zero]
        · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega,
            show (3 : ℕ) ≠ 4 by omega, add_zero]
          exact hQ_odd_coeff 3 ⟨1, by omega⟩
        · simp only [c4, OfNat.ofNat_ne_zero, ↓reduceIte, show (4 : ℕ) ≠ 2 by omega, add_zero,
            zero_add]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    -- Pin down `c4` and `c2` from `[X^{6*m + 7}]` and `[X^{6*m + 5}]` of `D - topTerm = 0`.
    set α : ℚ := (-1 : ℚ) ^ K * ((Nat.factorial (2 * K) : ℚ)⁻¹) ^ 3
    have hR_deg : (B * (Q - Polynomial.C α *
        ((Polynomial.X - Polynomial.C (3 * (K : ℚ))) *
          (Polynomial.X + Polynomial.C (K : ℚ)) ^ 3))).natDegree ≤ 6 * m + 4 := by
      have heq : D - topTerm = B * (Q - Polynomial.C α *
          ((Polynomial.X - Polynomial.C (3 * (K : ℚ))) *
            (Polynomial.X + Polynomial.C (K : ℚ)) ^ 3)) := by
        rw [hDQ, htop_eq]; simp only [α]; ring
      rwa [← heq]
    set R : Polynomial ℚ := Q - Polynomial.C α *
      ((Polynomial.X - Polynomial.C (3 * (K : ℚ))) * (Polynomial.X + Polynomial.C (K : ℚ)) ^ 3)
    have hR_le1 : R.natDegree ≤ 1 := by
      by_cases hR0 : R = 0
      · simp only [hR0, Polynomial.natDegree_zero, Nat.zero_le]
      · have := Polynomial.natDegree_mul hB_monic.ne_zero hR0
        rw [hB_deg] at this
        have hle : (B * R).natDegree ≤ 6 * m + 4 := hR_deg
        omega
    have hR_expand : R = Polynomial.C (c0 + 3 * α * (K : ℚ) ^ 4) +
        Polynomial.C (8 * α * (K : ℚ) ^ 3) * Polynomial.X +
        Polynomial.C (c2 + 6 * α * (K : ℚ) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (c4 - α) * Polynomial.X ^ 4 := by
      simp only [R, hQ_form, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
        Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    have hc4 : c4 = α := by
      have h0 : R.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hR_expand] at h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0
      norm_num at h0
      linarith
    have hc2 : c2 = -6 * α * (K : ℚ) ^ 2 := by
      have h0 : R.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hR_expand] at h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0
      norm_num at h0
      linarith
    -- Pin down `c0` by evaluating `D` at `x = K`: `F_K(K) = 0` and `F_m(K) = 2*K - 1`.
    have hFK : (zeilbergerPoly K).eval (K : ℚ) = 0 := by
      rw [zeilbergerPoly_eval, ← Nat.range_succ_eq_Icc_zero]
      have hrefl := Finset.sum_range_reflect
        (fun s : ℕ => ((K : ℚ) + (K : ℚ) - 2 * (s : ℚ)) * ratBinom ((K : ℚ) + (K : ℚ)) s ^ 3)
        (2 * K + 1)
      have hneg : (∑ j ∈ Finset.range (2 * K + 1),
          ((K : ℚ) + (K : ℚ) - 2 * ((2 * K + 1 - 1 - j : ℕ) : ℚ)) *
            ratBinom ((K : ℚ) + (K : ℚ)) (2 * K + 1 - 1 - j) ^ 3) =
          -(∑ s ∈ Finset.range (2 * K + 1),
            ((K : ℚ) + (K : ℚ) - 2 * (s : ℚ)) * ratBinom ((K : ℚ) + (K : ℚ)) s ^ 3) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hle : s ≤ 2 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Nat.add_sub_cancel, show (K : ℚ) + (K : ℚ) = ((2 * K : ℕ) : ℚ) by push_cast; ring,
          ratBinom_natCast, ratBinom_natCast, ← Nat.choose_symm hle, Nat.cast_sub hle]
        push_cast; ring
      linarith
    have hFm : (zeilbergerPoly m).eval (K : ℚ) = 2 * (K : ℚ) - 1 := by
      rw [zeilbergerPoly_eval, ← Nat.range_succ_eq_Icc_zero]
      have hsum : (∑ s ∈ Finset.range (2 * m + 1),
          ((K : ℚ) + (m : ℚ) - 2 * (s : ℚ)) * ratBinom ((K : ℚ) + (m : ℚ)) s ^ 3) =
          (∑ s ∈ Finset.range (2 * m + 2),
            (((2 * m + 1 : ℕ) : ℚ) - 2 * (s : ℚ)) * ratBinom ((2 * m + 1 : ℕ) : ℚ) s ^ 3) -
          (((2 * m + 1 : ℕ) : ℚ) - 2 * ((2 * m + 1 : ℕ) : ℚ)) *
            ratBinom ((2 * m + 1 : ℕ) : ℚ) (2 * m + 1) ^ 3 := by
        conv_rhs => rw [Finset.sum_range_succ, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun s _ => by simp only [K]; push_cast; ring_nf
      have hzero : (∑ s ∈ Finset.range (2 * m + 2),
          (((2 * m + 1 : ℕ) : ℚ) - 2 * (s : ℚ)) * ratBinom ((2 * m + 1 : ℕ) : ℚ) s ^ 3) = 0 := by
        have hrefl := Finset.sum_range_reflect
          (fun s : ℕ => (((2 * m + 1 : ℕ) : ℚ) - 2 * (s : ℚ)) *
            ratBinom ((2 * m + 1 : ℕ) : ℚ) s ^ 3) (2 * m + 2)
        have hneg : (∑ j ∈ Finset.range (2 * m + 2),
            (((2 * m + 1 : ℕ) : ℚ) - 2 * ((2 * m + 2 - 1 - j : ℕ) : ℚ)) *
              ratBinom ((2 * m + 1 : ℕ) : ℚ) (2 * m + 2 - 1 - j) ^ 3) =
            -(∑ s ∈ Finset.range (2 * m + 2),
              (((2 * m + 1 : ℕ) : ℚ) - 2 * (s : ℚ)) * ratBinom ((2 * m + 1 : ℕ) : ℚ) s ^ 3) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hle : s ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [show 2 * m + 2 - 1 - s = 2 * m + 1 - s by omega, ratBinom_natCast, ratBinom_natCast,
            ← Nat.choose_symm hle, Nat.cast_sub hle]
          ring
        linarith
      rw [hsum, hzero, ratBinom_natCast, Nat.choose_self, Nat.cast_one]
      simp only [K]; push_cast; ring
    have hBK : B.eval (K : ℚ) = (Nat.factorial (2 * K - 1) : ℚ) ^ 3 := by
      simp only [B, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      have hpp : (∏ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((K : ℚ) - (x : ℚ)) ^ 3) =
          (∏ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((K : ℚ) - (x : ℚ))) ^ 3 :=
        Finset.prod_pow _ _ _
      rw [hpp]
      congr 1
      have hfac : (Nat.factorial (2 * m + 1) : ℚ) = ∏ r ∈ Finset.range (2 * m + 1),
          ((r : ℚ) + 1) := by
        clear * -
        induction (2 * m + 1) with
        | zero => simp only [Nat.factorial_zero, Nat.cast_one, Finset.range_zero, Finset.prod_empty]
        | succ t iht => rw [Nat.factorial_succ, Finset.prod_range_succ, ← iht]; push_cast; ring
      rw [show 2 * K - 1 = 2 * m + 1 by simp only [K]; omega, hfac]
      refine Finset.prod_bij (fun j _ => ((m : ℤ) - j).toNat) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨(m : ℤ) - (r : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hcast : ((((m : ℤ) - j).toNat : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := by
          have : ((((m : ℤ) - j).toNat : ℕ) : ℤ) = (m : ℤ) - j := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]; simp only [K]; push_cast; ring
    have hc0 : c0 = (21 * (K : ℚ) - 8) * (K : ℚ) ^ 3 * α := by
      have hev := congrArg (Polynomial.eval (K : ℚ)) hDQ
      simp only [D, hQ_form, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hFK, hFm, hBK, mul_zero,
        zero_sub] at hev
      have hfac2K :
          (Nat.factorial (2 * K) : ℚ) = 2 * (K : ℚ) * (Nat.factorial (2 * K - 1) : ℚ) := by
        conv_lhs => rw [show 2 * K = (2 * K - 1) + 1 by omega, Nat.factorial_succ]
        push_cast
        rw [show ((2 * K - 1 : ℕ) : ℚ) + 1 = 2 * (K : ℚ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * K)]; push_cast; ring]
      have hfnz : (Nat.factorial (2 * K - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hKnz : (K : ℚ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      have hsign : (-1 : ℚ) ^ m = -((-1 : ℚ) ^ K) := by simp only [K, pow_succ]; ring
      rw [hsign, hc2, hc4] at hev
      have hprod_α : (Nat.factorial (2 * K - 1) : ℚ) ^ 3 * α =
          (-1 : ℚ) ^ K / (8 * (K : ℚ) ^ 3) := by
        simp only [α, hfac2K]; field_simp; ring
      have h1 : (Nat.factorial (2 * K - 1) : ℚ) ^ 3 *
          (c0 - (21 * (K : ℚ) - 8) * (K : ℚ) ^ 3 * α) = 0 := by
        have hlin : (Nat.factorial (2 * K - 1) : ℚ) ^ 3 *
            (c0 + -6 * α * (K : ℚ) ^ 2 * (K : ℚ) ^ 2 + α * (K : ℚ) ^ 4) =
            (Nat.factorial (2 * K - 1) : ℚ) ^ 3 * (c0 - (21 * (K : ℚ) - 8) * (K : ℚ) ^ 3 * α) +
              ((Nat.factorial (2 * K - 1) : ℚ) ^ 3 * α) *
                (8 * (K : ℚ) ^ 3 * (2 * (K : ℚ) - 1)) := by ring
        rw [hprod_α] at hlin
        have hcanc : (-1 : ℚ) ^ K / (8 * (K : ℚ) ^ 3) * (8 * (K : ℚ) ^ 3 * (2 * (K : ℚ) - 1)) =
            (-1 : ℚ) ^ K * (2 * (K : ℚ) - 1) := by field_simp
        rw [hcanc] at hlin
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hfnz))
    -- Evaluate `D = B * Q` at `x` and match factorials.
    have hev := congrArg (Polynomial.eval x) hDQ
    simp only [D, hB_eq, hQ_form, hc0, hc2, hc4, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod] at hev
    rw [hev]
    have hprod_j : (∏ j ∈ Finset.Icc 1 m, (x ^ 2 - (j : ℚ) ^ 2) ^ 3) =
        (-1 : ℚ) ^ m * (Nat.factorial m : ℚ) ^ 6 *
          ∏ j ∈ Finset.Icc 1 m, (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3 := by
      have hpt : ∀ j ∈ Finset.Icc 1 m, (x ^ 2 - (j : ℚ) ^ 2) ^ 3 =
          (-1 : ℚ) * (j : ℚ) ^ 6 * (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3 := by
        intro j hj
        have hjq : (j : ℚ) ≠ 0 := by rw [Finset.mem_Icc] at hj; exact_mod_cast (by omega : j ≠ 0)
        field_simp; ring
      rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Nat.card_Icc, show m + 1 - 1 = m by omega, Finset.prod_pow]
      have hfm : (∏ j ∈ Finset.Icc 1 m, (j : ℚ)) = (Nat.factorial m : ℚ) := by
        clear * -
        induction m with
        | zero =>
          rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, Nat.factorial_zero, Nat.cast_one]
        | succ t iht =>
          have hu : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : t + 1 ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
          rw [hu, Finset.prod_insert hnm, iht, Nat.factorial_succ]; push_cast; rfl
      rw [hfm]
    have hfacK : (Nat.factorial m : ℚ) ^ 6 * α =
        -((-1 : ℚ) ^ m) / ((K : ℚ) ^ 6 * (Nat.choose (2 * K) K : ℚ) ^ 3) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : K ≤ 2 * K)
      rw [show 2 * K - K = K by omega] at hc
      have hcq : (Nat.factorial (2 * K) : ℚ) =
          (Nat.choose (2 * K) K : ℚ) * (Nat.factorial K : ℚ) ^ 2 := by
        have : (Nat.choose (2 * K) K : ℚ) * (Nat.factorial K : ℚ) * (Nat.factorial K : ℚ) =
            (Nat.factorial (2 * K) : ℚ) := by exact_mod_cast hc
        linarith
      have hfK : (Nat.factorial K : ℚ) = (K : ℚ) * (Nat.factorial m : ℚ) := by
        simp only [K, Nat.factorial_succ]; push_cast; rfl
      have hfnz : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hKnz : (K : ℚ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      have hcnz : (Nat.choose (2 * K) K : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hsign : (-1 : ℚ) ^ K = -((-1 : ℚ) ^ m) := by simp only [K, pow_succ]; ring
      simp only [α, hcq, hfK, hsign]
      field_simp
    have hmsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hKnz : (K : ℚ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have hcnz : (Nat.choose (2 * K) K : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [hprod_j]
    calc
      x ^ 3 * ((-1 : ℚ) ^ m * (Nat.factorial m : ℚ) ^ 6 *
          ∏ j ∈ Finset.Icc 1 m, (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3) *
          ((21 * (K : ℚ) - 8) * (K : ℚ) ^ 3 * α + -6 * α * (K : ℚ) ^ 2 * x ^ 2 + α * x ^ 4)
          = x ^ 3 * ((-1 : ℚ) ^ m * ((Nat.factorial m : ℚ) ^ 6 * α)) *
              ((21 * (K : ℚ) - 8) * (K : ℚ) ^ 3 - 6 * (K : ℚ) ^ 2 * x ^ 2 + x ^ 4) *
              ∏ j ∈ Finset.Icc 1 m, (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3 := by ring
      _ = -(x ^ 3 * (((21 * (K : ℚ) - 8) - 6 * x ^ 2 / (K : ℚ) + x ^ 4 / (K : ℚ) ^ 3) /
            ((K : ℚ) ^ 3 * (Nat.choose (2 * K) K : ℚ) ^ 3) *
            ∏ j ∈ Finset.Icc 1 m, (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3)) := by
          rw [hfacK]
          have h1 : (-1 : ℚ) ^ m * (-(-1 : ℚ) ^ m /
              ((K : ℚ) ^ 6 * (Nat.choose (2 * K) K : ℚ) ^ 3)) =
              -(1 / ((K : ℚ) ^ 6 * (Nat.choose (2 * K) K : ℚ) ^ 3)) := by
            field_simp; linarith
          rw [h1]
          field_simp

/-- Helper: `binom(2 * r, r)` and `r` are coprime to `p` whenever `1 ≤ r` and `2 * r < p`. -/
private lemma coprime_r_centralBinom {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrp : 2 * r < p) :
    IsPadicZeroMod p 0 (((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)⁻¹) := by
  have hcop_r : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr1 (by omega))
  have hcop_c : Nat.Coprime p (Nat.choose (2 * r) r) := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    have hdvd : p ∣ Nat.factorial (2 * r) := hfac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    have := Nat.rec (motive := fun k => p ∣ k.factorial → p ≤ k) (fun h => absurd h hp.not_dvd_one) (fun m ih h => (hp.dvd_mul.mp (Nat.factorial_succ m ▸ h)).elim (Nat.le_of_dvd (Nat.succ_pos m)) (fun h' => (ih h').trans (Nat.le_succ m))) (2 * r) hdvd
    omega
  have hc : IsCoprime (p : ℤ) ((r : ℤ) ^ 3 * (Nat.choose (2 * r) r : ℤ) ^ 3) :=
    (Nat.isCoprime_iff_coprime.mpr hcop_r).pow_right.mul_right
      (Nat.isCoprime_iff_coprime.mpr hcop_c).pow_right
  have hnz : (r : ℤ) ^ 3 * (Nat.choose (2 * r) r : ℤ) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (by omega))
      (pow_ne_zero 3 (by exact_mod_cast (Nat.choose_pos (by omega : r ≤ 2 * r)).ne'))
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
    isPadicZeroMod_inv_of_coprime p _ hnz hc

/-- Supercongruence for the `(p - 1) / 3` truncation of the Zeilberger `ζ(2)` series: for every
prime `p ≡ 1 (mod 3)`, `∑_{r = 1}^{(p - 1) / 3} (21 * r - 8) / (r^3 * C(2*r, r)^3) ≡ 0 (mod p^2)`
in `ℤ_{(p)}`. -/
theorem zeilberger_third_supercongruence (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    IsPadicZeroMod p 2 (zeilbergerThirdSum p) := by
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    by_contra hlt; have : p ≤ 6 := by omega
    exact hlt (prime_ge_seven_of_mod3_eq1 hp hmod)
  set M : ℕ := (p - 1) / 3
  have hpM : p = 3 * M + 1 := by omega
  have hM_even : Even M := by
    rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩
    exact ⟨t - M, by omega⟩
  -- 1. `sunCubicSum (2 * M) = 8 * F_M(p)` by `cubic_binomial_sum_identity (2 * M + 1)`.
  have hcub : (sunCubicSum (2 * M) : ℚ) =
      8 * ∑ s ∈ Finset.Icc 0 (2 * M),
        ((p : ℚ) + (M : ℚ) - 2 * (s : ℚ)) * ratBinom ((p : ℚ) + (M : ℚ)) s ^ 3 := by
    have hc := cubic_binomial_sum_identity (2 * M + 1) (by omega)
    rw [← sunCubicSum_eq_range, show 2 * (2 * M + 1) - 1 = p + M by omega,
      Nat.range_succ_eq_Icc_zero] at hc
    have hcq : (sunCubicSum (2 * M) : ℚ) = 8 * ∑ s ∈ Finset.Icc 0 (2 * M),
        (2 * ((2 * M + 1 : ℕ) : ℚ) - 1 - 2 * (s : ℚ)) *
          (Nat.choose (p + M) s : ℚ) ^ 3 := by exact_mod_cast hc
    rw [hcq]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ratBinom_natCast, Nat.cast_add p M]
    have hlin : 2 * ((2 * M + 1 : ℕ) : ℚ) - 1 - 2 * (s : ℚ) =
        (p : ℚ) + (M : ℚ) - 2 * (s : ℚ) := by rw [hpM]; push_cast; ring
    exact congrArg (· * ratBinom ((p : ℚ) + (M : ℚ)) s ^ 3) (by push_cast at hlin ⊢; linarith)
  -- 2. Apply `sun_supercongruence_odd p 1` to get `F_M(p) - p ≡ 0 (mod p ^ 5)`.
  have hsun : IsPadicZeroMod p 5 ((sunCubicSum (2 * M) : ℚ) - 8 * (p : ℚ)) := by
    have hs := sun_supercongruence_odd p 1 hp (by omega) le_rfl (by simpa only [pow_one] using hmod)
    simp only [pow_one, show 2 * p / 3 = 2 * M by omega, show 1 + 4 = 5 from rfl] at hs
    have hdvd : (p : ℤ) ^ 5 ∣ (sunCubicSum (2 * M) - 8 * (p : ℤ)) :=
      Int.modEq_iff_dvd.mp hs.symm
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      isPadicZeroMod_intCast p 5 _ hdvd
  have hFM_mod : IsPadicZeroMod p 5
      ((∑ s ∈ Finset.Icc 0 (2 * M),
        ((p : ℚ) + (M : ℚ) - 2 * (s : ℚ)) * ratBinom ((p : ℚ) + (M : ℚ)) s ^ 3) - (p : ℚ)) := by
    rw [hcub, show 8 * (∑ s ∈ Finset.Icc 0 (2 * M),
        ((p : ℚ) + (M : ℚ) - 2 * (s : ℚ)) * ratBinom ((p : ℚ) + (M : ℚ)) s ^ 3) - 8 * (p : ℚ) =
      8 * ((∑ s ∈ Finset.Icc 0 (2 * M),
        ((p : ℚ) + (M : ℚ) - 2 * (s : ℚ)) * ratBinom ((p : ℚ) + (M : ℚ)) s ^ 3) - (p : ℚ))
      by ring] at hsun
    have hinv8 : IsPadicZeroMod p 0 ((8 : ℚ)⁻¹) :=
      isPadicZeroMod_inv_of_coprime p 8 (by norm_num)
        (by simpa only [show ((2 : ℤ) ^ 3) = 8 by norm_num] using
          IsCoprime.pow_right (n := 3) (coprime_prime_of_ge5 hp (by omega)).1)
    simpa only [zero_add, inv_mul_cancel_left₀ (by norm_num : (8 : ℚ) ≠ 0)] using
      isPadicZeroMod_mul hinv8 hsun
  -- 3. Apply `zeilberger_polynomial_deformation M p` to get `p^3 * fullSum ≡ 0 (mod p^5)`.
  set Sfull : ℚ := ∑ k ∈ Finset.Icc 1 M,
    ((21 * (k : ℚ) - 8) - 6 * (p : ℚ) ^ 2 / (k : ℚ) + (p : ℚ) ^ 4 / (k : ℚ) ^ 3) /
      ((k : ℚ) ^ 3 * (Nat.choose (2 * k) k : ℚ) ^ 3) *
      ∏ j ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3
  have hdef : (∑ s ∈ Finset.Icc 0 (2 * M),
      ((p : ℚ) + (M : ℚ) - 2 * (s : ℚ)) * ratBinom ((p : ℚ) + (M : ℚ)) s ^ 3) =
      (p : ℚ) - (p : ℚ) ^ 3 * Sfull := by
    have hd := zeilberger_polynomial_deformation M (p : ℚ)
    rw [hM_even.neg_one_pow, one_mul] at hd
    exact hd
  rw [hdef, show (p : ℚ) - (p : ℚ) ^ 3 * Sfull - (p : ℚ) = -((p : ℚ) ^ 3 * Sfull) by ring]
    at hFM_mod
  have hfull : IsPadicZeroMod p 2 Sfull := by
    have h1 : IsPadicZeroMod p 5 ((p : ℚ) * ((p : ℚ) * ((p : ℚ) * Sfull))) := by
      have hn := isPadicZeroMod_neg hFM_mod
      rwa [neg_neg, show (p : ℚ) ^ 3 * Sfull = (p : ℚ) * ((p : ℚ) * ((p : ℚ) * Sfull)) by ring]
        at hn
    exact isPadicZeroMod_div_p hp.ne_zero
      (isPadicZeroMod_div_p hp.ne_zero (isPadicZeroMod_div_p hp.ne_zero h1))
  -- 4. Each summand agrees with `(21*k - 8) / (k^3 * C(2*k, k)^3)` modulo `p ^ 2`.
  have hdiff : IsPadicZeroMod p 2
      ((∑ k ∈ Finset.Icc 1 M,
        ((21 * (k : ℚ) - 8) - 6 * (p : ℚ) ^ 2 / (k : ℚ) + (p : ℚ) ^ 4 / (k : ℚ) ^ 3) /
          ((k : ℚ) ^ 3 * (Nat.choose (2 * k) k : ℚ) ^ 3) *
          ∏ j ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3) -
        zeilbergerThirdSum p) := by
    unfold zeilbergerThirdSum
    rw [show (p - 1) / 3 = M from rfl, ← Finset.sum_sub_distrib]
    refine isPadicZeroMod_sum p 2 _ _ fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hden0 := coprime_r_centralBinom hp hk.1 (by omega)
    have hinv_k : IsPadicZeroMod p 0 ((k : ℚ)⁻¹) :=
      isPadicZeroMod_inv_of_coprime p (k : ℤ) (by omega)
        (Nat.isCoprime_iff_coprime.mpr
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 (by omega))))
    have hp2 : IsPadicZeroMod p 2 ((p : ℚ) ^ 2) := by
      rw [← Int.cast_natCast, ← Int.cast_pow]
      exact isPadicZeroMod_intCast p 2 ((p : ℤ) ^ 2) (dvd_refl _)
    have hP_mod : IsPadicZeroMod p 2
        ((∏ j ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3) - 1) := by
      have hfactor : ∀ j ∈ Finset.Icc 1 (k - 1),
          IsPadicZeroMod p 2 ((1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3 - 1) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        set u : ℚ := (p : ℚ) ^ 2 / (j : ℚ) ^ 2
        have hu2 : IsPadicZeroMod p 2 u := by
          have hij : IsPadicZeroMod p 0 (((j : ℚ) ^ 2)⁻¹) := by
            rw [← Int.cast_natCast, ← Int.cast_pow]
            exact isPadicZeroMod_inv_of_coprime p ((j : ℤ) ^ 2) (pow_ne_zero 2 (by omega))
              ((Nat.isCoprime_iff_coprime.mpr
                (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj.1 (by omega)))).pow_right)
          simpa only [u, div_eq_mul_inv, add_zero] using isPadicZeroMod_mul hp2 hij
        have hu0 : IsPadicZeroMod p 0 u := isPadicZeroMod_mono (by omega) hu2
        rw [show (1 - u) ^ 3 - 1 = u * (-3 + 3 * u - u ^ 2) by ring]
        have hpol : IsPadicZeroMod p 0 (-3 + 3 * u - u ^ 2) :=
          isPadicZeroMod_sub
            (isPadicZeroMod_add (isPadicZeroMod_neg_ofNat p 3)
              (isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) hu0))
            ((by rw [sq]; exact isPadicZeroMod_mul hu0 hu0))
        simpa only [add_zero] using isPadicZeroMod_mul hu2 hpol
      have hind : ∀ T : Finset ℕ,
          (∀ j ∈ T, IsPadicZeroMod p 2 ((1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3 - 1)) →
          IsPadicZeroMod p 2 ((∏ j ∈ T, (1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3) - 1) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, sub_self]; exact isPadicZeroMod_zero p 2
        | @insert a T ha ihT =>
          rw [Finset.prod_insert ha]
          set fa : ℚ := (1 - (p : ℚ) ^ 2 / (a : ℚ) ^ 2) ^ 3
          set PT : ℚ := ∏ j ∈ T, (1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3
          have hfa := hT a (Finset.mem_insert_self a T)
          have hPT := ihT fun j hj => hT j (Finset.mem_insert_of_mem hj)
          have hfa0 : IsPadicZeroMod p 0 fa := by
            simpa only [sub_add_cancel] using
              isPadicZeroMod_add (isPadicZeroMod_mono (by omega) hfa) (isPadicZeroMod_one p)
          rw [show fa * PT - 1 = fa * (PT - 1) + (fa - 1) by ring]
          refine isPadicZeroMod_add ?_ hfa
          simpa only [zero_add] using isPadicZeroMod_mul hfa0 hPT
      exact hind _ hfactor
    set P : ℚ := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) ^ 2 / (j : ℚ) ^ 2) ^ 3
    have hP0 : IsPadicZeroMod p 0 P := by
      simpa only [sub_add_cancel] using
        isPadicZeroMod_add (isPadicZeroMod_mono (by omega) hP_mod) (isPadicZeroMod_one p)
    set extra : ℚ := -6 * (p : ℚ) ^ 2 / (k : ℚ) + (p : ℚ) ^ 4 / (k : ℚ) ^ 3
    have hextra : IsPadicZeroMod p 2 extra := by
      have t1 : IsPadicZeroMod p 2 (-6 * (p : ℚ) ^ 2 / (k : ℚ)) := by
        rw [show -6 * (p : ℚ) ^ 2 / (k : ℚ) = (-6 : ℚ) * (k : ℚ)⁻¹ * (p : ℚ) ^ 2 by ring]
        simpa only [zero_add] using isPadicZeroMod_mul
          (isPadicZeroMod_mul (isPadicZeroMod_neg_ofNat p 6) hinv_k) hp2
      have t2 : IsPadicZeroMod p 2 ((p : ℚ) ^ 4 / (k : ℚ) ^ 3) := by
        rw [show (p : ℚ) ^ 4 / (k : ℚ) ^ 3 = ((k : ℚ)⁻¹) ^ 3 * ((p : ℚ) ^ 2 * (p : ℚ) ^ 2) by
          ring]
        have hk3 : IsPadicZeroMod p 0 (((k : ℚ)⁻¹) ^ 3) := by
          simpa only [mul_zero] using isPadicZeroMod_pow 3 hinv_k
        exact isPadicZeroMod_mono (by omega : 2 ≤ 4)
          (by simpa only [zero_add] using isPadicZeroMod_mul hk3 (isPadicZeroMod_mul hp2 hp2))
      exact isPadicZeroMod_add t1 t2
    set D : ℚ := (k : ℚ) ^ 3 * (Nat.choose (2 * k) k : ℚ) ^ 3
    rw [show ((21 * (k : ℚ) - 8) - 6 * (p : ℚ) ^ 2 / (k : ℚ) + (p : ℚ) ^ 4 / (k : ℚ) ^ 3) /
        D * P - (21 * (k : ℚ) - 8) / D =
      D⁻¹ * (((21 * (k : ℚ) - 8) * (P - 1)) + extra * P) by simp only [extra]; ring]
    have h21 : IsPadicZeroMod p 0 (21 * (k : ℚ) - 8) := by
      rw [show (21 * (k : ℚ) - 8 : ℚ) = ((21 * (k : ℤ) - 8 : ℤ) : ℚ) by push_cast; ring]
      exact isPadicZeroMod_of_int p _
    have p1 : IsPadicZeroMod p 2 ((21 * (k : ℚ) - 8) * (P - 1)) := by
      simpa only [zero_add] using isPadicZeroMod_mul h21 hP_mod
    have p2 : IsPadicZeroMod p 2 (extra * P) := by
      simpa only [add_zero] using isPadicZeroMod_mul hextra hP0
    simpa only [zero_add] using isPadicZeroMod_mul hden0 (isPadicZeroMod_add p1 p2)
  convert isPadicZeroMod_sub hfull hdiff using 1
  simp only [Sfull, zeilbergerThirdSum]
  ring

/-! ### Section 6: Full-block supercongruence, harmonic companion, and universal lifting -/

/-- Wolstenholme-type relation `H_{p - 1} ≡ -(p / 2) * H_{p - 1}^{(2)} (mod p ^ 3)` for every
prime `p ≥ 5`. -/
private lemma genHarmonic_one_add_half_p_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPadicZeroMod p 3 (genHarmonic 1 (p - 1) + (p : ℚ) / 2 * genHarmonic 2 (p - 1)) := by
  have h1 := prime_pow_harmonic_relations (p := p) (a := 1) hp hp5 le_rfl
  simp only [pow_one] at h1
  rcases h1 with ⟨_, _, hh1⟩
  have hrew : (∑ j ∈ Finset.Icc 1 (p - 1), (p : ℚ) / (j : ℚ)) +
      (∑ j ∈ Finset.Icc 1 (p - 1), ((p : ℚ) / (j : ℚ)) ^ 2) / 2 =
      (p : ℚ) * (genHarmonic 1 (p - 1) + (p : ℚ) / 2 * genHarmonic 2 (p - 1)) := by
    unfold genHarmonic
    rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by simp only [pow_one]; ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrew] at hh1
  exact isPadicZeroMod_div_p hp.ne_zero hh1

/-- Alternating harmonic sum identity `∑_{k = 1}^n (-1)^(k - 1) * C(n, k) / k = H_n`. -/
private lemma alternating_choose_div_eq_harmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * (Nat.choose n k : ℚ) / (k : ℚ)) =
      genHarmonic 1 n := by
  induction n with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [genHarmonic, hemp, Finset.sum_empty]
  | succ m ih =>
    have hu : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have hpascal : ∀ k ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ (k - 1) * (Nat.choose (m + 1) k : ℚ) / (k : ℚ) =
        (-1 : ℚ) ^ (k - 1) * (Nat.choose m k : ℚ) / (k : ℚ) +
          (-1 : ℚ) ^ (k - 1) * (Nat.choose (m + 1) k : ℚ) / ((m : ℚ) + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases k with _ | r
      · omega
      have habs : (m + 1) * Nat.choose m r = (r + 1) * Nat.choose (m + 1) (r + 1) := by
        have h := Nat.add_one_mul_choose_eq m r; linarith
      have habsq : ((m : ℚ) + 1) * (Nat.choose m r : ℚ) =
          ((r : ℚ) + 1) * (Nat.choose (m + 1) (r + 1) : ℚ) := by exact_mod_cast habs
      have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hcore : ((Nat.choose m r : ℚ) + (Nat.choose m (r + 1) : ℚ)) / ((r : ℚ) + 1) =
          (Nat.choose m (r + 1) : ℚ) / ((r : ℚ) + 1) +
            (Nat.choose (m + 1) (r + 1) : ℚ) / ((m : ℚ) + 1) := by
        rw [add_div, add_comm]
        congr 1
        rw [div_eq_div_iff hr1 hm1]
        linear_combination habsq
      have hsp : (-1 : ℚ) ^ r * ((Nat.choose m r : ℚ) + (Nat.choose m (r + 1) : ℚ)) /
            ((r : ℚ) + 1) =
          (-1 : ℚ) ^ r * (Nat.choose m (r + 1) : ℚ) / ((r : ℚ) + 1) +
            (-1 : ℚ) ^ r * (Nat.choose (m + 1) (r + 1) : ℚ) / ((m : ℚ) + 1) := by
        linear_combination (-1 : ℚ) ^ r * hcore
      conv_lhs => rw [Nat.choose_succ_succ]
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hsp
    have hsum_alt : (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (Nat.choose (m + 1) k : ℚ)) =
        1 := by
      have hbin := (add_pow (-1 : ℚ) 1 (m + 1)).symm
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), Finset.sum_range_succ'] at hbin
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hbin
      have hbij : (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℚ) ^ (k - 1) * (Nat.choose (m + 1) k : ℚ)) =
          -(∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ (r + 1) * (Nat.choose (m + 1) (r + 1) : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        refine (Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_).symm
        · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
        · intro r1 _ r2 _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r _; rw [Nat.add_sub_cancel, pow_succ]; ring
      linarith
    have hsplit : (∑ k ∈ Finset.Icc 1 (m + 1),
        (-1 : ℚ) ^ (k - 1) * (Nat.choose (m + 1) k : ℚ) / (k : ℚ)) =
        (∑ k ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (k - 1) * (Nat.choose m k : ℚ) / (k : ℚ)) +
        (∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : ℚ) ^ (k - 1) * (Nat.choose (m + 1) k : ℚ)) / ((m : ℚ) + 1) := by
      conv_lhs => rw [hu, Finset.sum_insert hnm, Finset.sum_congr rfl hpascal,
        Finset.sum_add_distrib]
      conv_rhs => rw [hu, Finset.sum_insert hnm, add_div, Finset.sum_div]
      push_cast; ring
    rw [hsplit, ih, hsum_alt]
    unfold genHarmonic
    rw [hu, Finset.sum_insert hnm, pow_one]
    push_cast; ring

/-- Multiple harmonic congruence
`∑_{k = 1}^{p - 1} H_{k - 1} / k ^ 2 ≡ (3 / (2 * p)) * H_{p - 1}^{(2)}
(mod p)` for every prime `p ≥ 5`. -/
private lemma sum_harmonic_div_sq_mod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPadicZeroMod p 1
      ((∑ k ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (k - 1) / (k : ℚ) ^ 2) -
        3 / (2 * (p : ℚ)) * genHarmonic 2 (p - 1)) := by
  -- First-order product expansion `∏_{i = 1}^L (1 - p / i) ≡ 1 - p * H_L (mod p ^ 2)`.
  have hprod_mod2 : ∀ L : ℕ, L < p →
      IsPadicZeroMod p 2
        ((∏ i ∈ Finset.Icc 1 L, (1 - (p : ℚ) / (i : ℚ))) - (1 - (p : ℚ) * genHarmonic 1 L)) := by
    intro L hLp
    induction L with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [genHarmonic, hemp, Finset.prod_empty, Finset.sum_empty, mul_zero, sub_zero,
        sub_self]
      exact isPadicZeroMod_zero p 2
    | succ m ih =>
      have hu : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      have hih := ih (by omega)
      have hH : genHarmonic 1 (m + 1) = genHarmonic 1 m + 1 / ((m + 1 : ℕ) : ℚ) := by
        simp only [genHarmonic, hu, Finset.sum_insert hnm, pow_one, add_comm]
      rw [hu, Finset.prod_insert hnm, hH]
      set P : ℚ := ∏ i ∈ Finset.Icc 1 m, (1 - (p : ℚ) / (i : ℚ))
      set u : ℚ := (p : ℚ) / ((m + 1 : ℕ) : ℚ)
      have hu1 : IsPadicZeroMod p 1 u := by
        simpa only [pow_one] using isPadicZeroMod_q_div_nat (a := 1) hp (m + 1) (by omega)
          (by simpa only [pow_one] using hLp)
      have hHm : IsPadicZeroMod p 0 (genHarmonic 1 m) :=
        isPadicZeroMod_sum p 0 _ _ fun i hi => by
          rw [Finset.mem_Icc] at hi
          simpa only [pow_one, one_div, Int.cast_natCast] using
            isPadicZeroMod_inv_of_coprime p (i : ℤ) (by omega)
              (Nat.isCoprime_iff_coprime.mpr
                (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi.1 (by omega))))
      have hpHm : IsPadicZeroMod p 1 ((p : ℚ) * genHarmonic 1 m) := by
        simpa only [add_zero] using isPadicZeroMod_mul
          (by simpa only [pow_one, Int.cast_natCast] using
            isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)) hHm
      have hr : (1 - u) * P - (1 - (p : ℚ) * (genHarmonic 1 m + 1 / ((m + 1 : ℕ) : ℚ))) =
          (1 - u) * (P - (1 - (p : ℚ) * genHarmonic 1 m)) + u * ((p : ℚ) * genHarmonic 1 m) := by
        simp only [u]; ring
      rw [hr]
      refine isPadicZeroMod_add ?_ (isPadicZeroMod_mul hu1 hpHm)
      simpa only [zero_add] using isPadicZeroMod_mul
        (isPadicZeroMod_sub (isPadicZeroMod_one p) (isPadicZeroMod_mono (by omega) hu1)) hih
  -- Expand `H_{p - 1} = ∑_{k = 1}^{p - 1} (-1)^(k - 1) * C(p, k) / k` modulo `p ^ 3`.
  have halt : genHarmonic 1 (p - 1) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        (p : ℚ) / (k : ℚ) ^ 2 * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) / (i : ℚ)) := by
    have ha := (alternating_choose_div_eq_harmonic p).symm
    have hu : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
    have hHp : genHarmonic 1 p = 1 / (p : ℚ) + genHarmonic 1 (p - 1) := by
      simp only [genHarmonic, hu, Finset.sum_insert hnm, pow_one]
    have hodd : Even (p - 1) := by
      rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩; exact ⟨t, by omega⟩
    rw [hHp, hu, Finset.sum_insert hnm, Nat.choose_self, Nat.cast_one, mul_one,
      hodd.neg_one_pow] at ha
    have ha' : genHarmonic 1 (p - 1) =
        ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℚ) ^ (k - 1) * (Nat.choose p k : ℚ) / (k : ℚ) := by
      linarith
    rw [ha']
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hck : (Nat.choose p k : ℚ) = ((p : ℚ) / (k : ℚ)) * (Nat.choose (p - 1) (k - 1) : ℚ) := by
      have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [show p - 1 + 1 = p by omega, show k - 1 + 1 = k by omega] at h
      have hq : (p : ℚ) * (Nat.choose (p - 1) (k - 1) : ℚ) =
          (Nat.choose p k : ℚ) * (k : ℚ) := by exact_mod_cast h
      have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [div_mul_eq_mul_div, eq_div_iff hkq]; linarith
    rw [hck, choose_sub_one_eq_prod p (k - 1) (by omega)]
    have hsq : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℚ) ^ (k - 1) * ((p : ℚ) / (k : ℚ) *
          ((-1 : ℚ) ^ (k - 1) * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) / (i : ℚ)))) / (k : ℚ)
          = ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1)) *
              ((p : ℚ) / (k : ℚ) ^ 2 * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) / (i : ℚ))) := by
            ring
      _ = (p : ℚ) / (k : ℚ) ^ 2 * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) / (i : ℚ)) := by
          rw [hsq, one_mul]
  have hexp : IsPadicZeroMod p 3
      (genHarmonic 1 (p - 1) -
        ((p : ℚ) * genHarmonic 2 (p - 1) -
          (p : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (k - 1) / (k : ℚ) ^ 2)) := by
    have hrhs : (p : ℚ) * genHarmonic 2 (p - 1) -
        (p : ℚ) ^ 2 * (∑ k ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (k - 1) / (k : ℚ) ^ 2) =
        ∑ k ∈ Finset.Icc 1 (p - 1),
          (p : ℚ) / (k : ℚ) ^ 2 * (1 - (p : ℚ) * genHarmonic 1 (k - 1)) := by
      unfold genHarmonic
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [halt, hrhs, ← Finset.sum_sub_distrib]
    refine isPadicZeroMod_sum p 3 _ _ fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← mul_sub]
    have hpk2 : IsPadicZeroMod p 1 ((p : ℚ) / (k : ℚ) ^ 2) := by
      have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
        simpa only [Int.cast_natCast] using
          isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
      have hk2 : IsPadicZeroMod p 0 (((k : ℚ) ^ 2)⁻¹) := by
        rw [← Int.cast_natCast, ← Int.cast_pow]
        exact isPadicZeroMod_inv_of_coprime p ((k : ℤ) ^ 2) (pow_ne_zero 2 (by omega))
          ((Nat.isCoprime_iff_coprime.mpr
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 (by omega)))).pow_right)
      simpa only [div_eq_mul_inv, add_zero] using isPadicZeroMod_mul hp1 hk2
    exact isPadicZeroMod_mul hpk2 (hprod_mod2 (k - 1) (by omega))
  have hcomb : IsPadicZeroMod p 3
      ((p : ℚ) ^ 2 * ((∑ k ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (k - 1) / (k : ℚ) ^ 2) -
        3 / (2 * (p : ℚ)) * genHarmonic 2 (p - 1))) := by
    have hw := genHarmonic_one_add_half_p_two hp hp5
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hr : (p : ℚ) ^ 2 * ((∑ k ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (k - 1) / (k : ℚ) ^ 2) -
        3 / (2 * (p : ℚ)) * genHarmonic 2 (p - 1)) =
        (genHarmonic 1 (p - 1) -
          ((p : ℚ) * genHarmonic 2 (p - 1) -
            (p : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (k - 1) / (k : ℚ) ^ 2)) -
        (genHarmonic 1 (p - 1) + (p : ℚ) / 2 * genHarmonic 2 (p - 1)) := by
      field_simp; ring
    rw [hr]
    exact isPadicZeroMod_sub hexp hw
  exact isPadicZeroMod_div_p hp.ne_zero
    (isPadicZeroMod_div_p hp.ne_zero (by simpa only [sq, mul_assoc] using hcomb))

/-- Classical congruence `H_{p - 1}^{(2)} ≡ (2 / 3) * p * B_{p - 3} (mod p ^ 2)` for every prime
`p ≥ 5`, proved from Faulhaber's formula (`sum_range_pow`) and Lagrange's polynomial congruence. -/
private lemma genHarmonic_two_mod_p_sq_bernoulli {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPadicZeroMod p 2 (genHarmonic 2 (p - 1) - 2 / 3 * (p : ℚ) * bernoulli (p - 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- 1. Power sums `∑_{x = 1}^{p - 1} x ^ m` are divisible by `p` for `1 ≤ m ≤ p - 2`.
  have hpow_dvd : ∀ m : ℕ, 1 ≤ m → m ≤ p - 2 →
      (p : ℤ) ∣ ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℤ) ^ m := by
    intro m hm1 hmp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hbij : (∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ m) =
        ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) := by
      refine Finset.sum_bij (fun x hx => Units.mk0 (x : ZMod p) (by
          rw [Finset.mem_Icc] at hx
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt hx.1 (by omega)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro x1 hx1 x2 hx2 h
        rw [Finset.mem_Icc] at hx1 hx2
        have hv : (x1 : ZMod p) = (x2 : ZMod p) := congrArg Units.val h
        rw [← Nat.mod_eq_of_lt (by omega : x1 < p), ← Nat.mod_eq_of_lt (by omega : x2 < p),
          ← ZMod.val_natCast, ← ZMod.val_natCast, hv]
      · intro u _
        have hv0 : (u : ZMod p).val ≠ 0 :=
          fun h => u.ne_zero ((ZMod.val_eq_zero (u : ZMod p)).mp h)
        have hvp : (u : ZMod p).val < p := (u : ZMod p).val_lt
        exact ⟨(u : ZMod p).val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Units.ext (ZMod.natCast_zmod_val (u : ZMod p))⟩
    rw [hbij]
    rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
    set S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m
    have hgS : ((g : ZMod p) ^ m - 1) * S = 0 := by
      have hrot : (g : ZMod p) ^ m * S = S := by
        simp only [S, Finset.mul_sum]
        let eg : (ZMod p)ˣ ≃ (ZMod p)ˣ :=
          { toFun := fun u => g * u
            invFun := fun u => g⁻¹ * u
            left_inv := fun u => inv_mul_cancel_left g u
            right_inv := fun u => mul_inv_cancel_left g u }
        exact Fintype.sum_equiv eg _ _ fun u => by
          simp only [eg, Equiv.coe_fn_mk, Units.val_mul, mul_pow]
      rw [sub_mul, hrot, one_mul, sub_self]
    have hgne : (g : ZMod p) ^ m - 1 ≠ 0 := by
      intro h0
      have hgm1 : g ^ m = 1 := Units.ext (by
        simp only [Units.val_pow_eq_pow_val, Units.val_one]
        exact sub_eq_zero.mp h0)
      have hord : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hgm1
      have hcard : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
      rw [hcard] at hord
      have := Nat.le_of_dvd (by omega) hord
      omega
    exact (mul_eq_zero.mp hgS).resolve_left hgne
  -- 2. By strong induction via `sum_range_pow`, `bernoulli k` is `p`-integral for `k ≤ p - 2`,
  --    and `∑_{x = 1}^{p - 1} x ^ m ≡ p * B_m (mod p ^ 2)` for `1 ≤ m ≤ p - 2`.
  have hbern_int : ∀ k : ℕ, k ≤ p - 2 → IsPadicZeroMod p 0 (bernoulli k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkp
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [bernoulli_zero]; exact isPadicZeroMod_one p
      · have hfaul := sum_range_pow p k
        rw [Finset.sum_range_succ] at hfaul
        have htop : bernoulli k * (Nat.choose (k + 1) k : ℚ) * (p : ℚ) ^ (k + 1 - k) /
            ((k : ℚ) + 1) = (p : ℚ) * bernoulli k := by
          rw [Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
          have hk1q : (k : ℚ) + 1 ≠ 0 := by positivity
          push_cast; field_simp
        rw [htop] at hfaul
        have hinv_k1 : IsPadicZeroMod p 0 (((k : ℚ) + 1)⁻¹) := by
          rw [show (k : ℚ) + 1 = ((k + 1 : ℕ) : ℚ) by push_cast; rfl, ← Int.cast_natCast]
          exact isPadicZeroMod_inv_of_coprime p ((k + 1 : ℕ) : ℤ) (by omega)
            (Nat.isCoprime_iff_coprime.mpr
              (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
        have hlow : IsPadicZeroMod p 2
            (∑ i ∈ Finset.range k,
              bernoulli i * (Nat.choose (k + 1) i : ℚ) * (p : ℚ) ^ (k + 1 - i) /
                ((k : ℚ) + 1)) := by
          refine isPadicZeroMod_sum p 2 _ _ fun i hi => ?_
          have hik : i < k := Finset.mem_range.mp hi
          have hbi : IsPadicZeroMod p 0 (bernoulli i) := ih i hik (by omega)
          have hci : IsPadicZeroMod p 0 (Nat.choose (k + 1) i : ℚ) :=
            isPadicZeroMod_nat p (Nat.choose (k + 1) i)
          have hpi : IsPadicZeroMod p 2 ((p : ℚ) ^ (k + 1 - i)) :=
            isPadicZeroMod_mono (by omega : 2 ≤ k + 1 - i) (by
              rw [← Int.cast_natCast, ← Int.cast_pow]
              exact isPadicZeroMod_intCast p (k + 1 - i) _ (dvd_refl _))
          rw [div_eq_mul_inv]
          simpa only [zero_add, add_zero] using
            isPadicZeroMod_mul (isPadicZeroMod_mul (isPadicZeroMod_mul hbi hci) hpi) hinv_k1
        have hlhs : IsPadicZeroMod p 1 (∑ x ∈ Finset.range p, (x : ℚ) ^ k) := by
          have heq : (∑ x ∈ Finset.range p, (x : ℚ) ^ k) =
              ((∑ x ∈ Finset.Icc 1 (p - 1), (x : ℤ) ^ k : ℤ) : ℚ) := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ',
              Nat.cast_zero, zero_pow (by omega : k ≠ 0), add_zero]
            push_cast
            refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ (fun _ _ => by push_cast; rfl)
            · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
            · intro r1 _ r2 _ h; omega
            · intro x hx; rw [Finset.mem_Icc] at hx
              exact ⟨x - 1, Finset.mem_range.mpr (by omega), by omega⟩
          rw [heq]
          exact isPadicZeroMod_intCast p 1 _ (by simpa only [pow_one] using hpow_dvd k hk1 hkp)
        have hpB : IsPadicZeroMod p 1 ((p : ℚ) * bernoulli k) := by
          rw [show (p : ℚ) * bernoulli k =
            (∑ x ∈ Finset.range p, (x : ℚ) ^ k) -
              ∑ i ∈ Finset.range k,
                bernoulli i * (Nat.choose (k + 1) i : ℚ) * (p : ℚ) ^ (k + 1 - i) /
                  ((k : ℚ) + 1) by linarith]
          exact isPadicZeroMod_sub hlhs (isPadicZeroMod_mono (by omega) hlow)
        exact isPadicZeroMod_div_p hp.ne_zero hpB
  have hSp3 : IsPadicZeroMod p 2
      ((∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (p - 3)) - (p : ℚ) * bernoulli (p - 3)) := by
    set m : ℕ := p - 3
    have hfaul := sum_range_pow p m
    rw [Finset.sum_range_succ] at hfaul
    have htop : bernoulli m * (Nat.choose (m + 1) m : ℚ) * (p : ℚ) ^ (m + 1 - m) /
        ((m : ℚ) + 1) = (p : ℚ) * bernoulli m := by
      rw [Nat.choose_succ_self_right, show m + 1 - m = 1 by omega, pow_one]
      have hm1q : (m : ℚ) + 1 ≠ 0 := by positivity
      push_cast; field_simp
    have hrange : (∑ x ∈ Finset.range p, (x : ℚ) ^ m) =
        ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ m := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ',
        Nat.cast_zero, zero_pow (by omega : m ≠ 0), add_zero]
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ (fun _ _ => by push_cast; rfl)
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro r1 _ r2 _ h; omega
      · intro x hx; rw [Finset.mem_Icc] at hx
        exact ⟨x - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [htop, hrange] at hfaul
    rw [show (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ m) - (p : ℚ) * bernoulli m =
      ∑ i ∈ Finset.range m,
        bernoulli i * (Nat.choose (m + 1) i : ℚ) * (p : ℚ) ^ (m + 1 - i) / ((m : ℚ) + 1) by
      linarith]
    have hinv : IsPadicZeroMod p 0 (((m : ℚ) + 1)⁻¹) := by
      rw [show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; rfl, ← Int.cast_natCast]
      exact isPadicZeroMod_inv_of_coprime p ((m + 1 : ℕ) : ℤ) (by omega)
        (Nat.isCoprime_iff_coprime.mpr
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
    refine isPadicZeroMod_sum p 2 _ _ fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have hpi : IsPadicZeroMod p 2 ((p : ℚ) ^ (m + 1 - i)) :=
      isPadicZeroMod_mono (by omega : 2 ≤ m + 1 - i) (by
        rw [← Int.cast_natCast, ← Int.cast_pow]
        exact isPadicZeroMod_intCast p (m + 1 - i) _ (dvd_refl _))
    rw [div_eq_mul_inv]
    simpa only [zero_add, add_zero] using isPadicZeroMod_mul
      (isPadicZeroMod_mul (isPadicZeroMod_mul (hbern_int i (by omega))
        (isPadicZeroMod_nat p (Nat.choose (m + 1) i))) hpi) hinv
  -- 3. Lagrange polynomial `L(X) = ∏_{k = 1}^{p - 1} (X - k) ∈ ℤ[X]` satisfies `L ≡ X^(p - 1) - 1
  --    (mod p)` (including Wilson `(p - 1). ≡ -1 (mod p)`), and `a_0, a_1, a_2` are explicit.
  set L : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (k : ℤ))
  have hL_monic : L.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (k : ℤ)
  have hL_deg : L.natDegree = p - 1 := by
    dsimp only [L]
    rw [Polynomial.natDegree_prod _ (fun k : ℕ => Polynomial.X - Polynomial.C (k : ℤ))
      fun k _ => (Polynomial.monic_X_sub_C (k : ℤ)).ne_zero]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  have hL_zmod : L.map (Int.castRingHom (ZMod p)) = Polynomial.X ^ (p - 1) - 1 := by
    set Dp : Polynomial (ZMod p) :=
      L.map (Int.castRingHom (ZMod p)) - (Polynomial.X ^ (p - 1) - 1)
    suffices hD0 : Dp = 0 from sub_eq_zero.mp hD0
    by_contra hne
    have hdeg_lt : Dp.natDegree < p - 1 := by
      have hm1 : (L.map (Int.castRingHom (ZMod p))).Monic := hL_monic.map _
      have hd1 : (L.map (Int.castRingHom (ZMod p))).natDegree = p - 1 := by
        rw [hL_monic.natDegree_map, hL_deg]
      have hm2 : (Polynomial.X ^ (p - 1) - (1 : Polynomial (ZMod p))).Monic :=
        Polynomial.monic_X_pow_sub_C 1 (by omega)
      have hd2 : (Polynomial.X ^ (p - 1) - (1 : Polynomial (ZMod p))).natDegree = p - 1 :=
        Polynomial.natDegree_X_pow_sub_C
      by_contra hge
      push Not at hge
      have hle : Dp.natDegree ≤ p - 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by rw [hd1, hd2, max_self])
      have heq : Dp.natDegree = p - 1 := by omega
      have hlc : Dp.coeff (p - 1) = 0 := by
        have h1 : (L.map (Int.castRingHom (ZMod p))).coeff (p - 1) = 1 := by
          rw [← hd1]; exact hm1.leadingCoeff
        have h2 : ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).coeff (p - 1) = 1 := by
          have hl : ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1).leadingCoeff = 1 :=
            hm2.leadingCoeff
          rwa [Polynomial.leadingCoeff, hd2] at hl
        change (L.map (Int.castRingHom (ZMod p)) -
          ((Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) - 1)).coeff (p - 1) = 0
        rw [Polynomial.coeff_sub, h1, h2, sub_self]
      exact hne (Polynomial.leadingCoeff_eq_zero.mp (by rwa [Polynomial.leadingCoeff, heq]))
    let rootsSet : Finset (ZMod p) := (Finset.Icc 1 (p - 1)).image (fun k : ℕ => (k : ZMod p))
    have hcard : rootsSet.card = p - 1 := by
      rw [Finset.card_image_of_injOn]
      · rw [Nat.card_Icc]; omega
      · intro k1 hk1 k2 hk2 h
        simp only [Finset.coe_Icc, Set.mem_Icc] at hk1 hk2
        dsimp only at h
        have hv : ZMod.val (k1 : ZMod p) = ZMod.val (k2 : ZMod p) := congrArg ZMod.val h
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k1 < p),
          Nat.mod_eq_of_lt (by omega : k2 < p)] using hv
    have hsub : rootsSet.val ⊆ Dp.roots := by
      intro z hz
      have hz' : z ∈ rootsSet := hz
      rcases Finset.mem_image.mp hz' with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hkz : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hk.1 (by omega)
      have hev1 : (L.map (Int.castRingHom (ZMod p))).eval (k : ZMod p) = 0 := by
        have hmap : L.map (Int.castRingHom (ZMod p)) =
            ∏ i ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (i : ZMod p)) := by
          simp only [L, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Polynomial.map_C, eq_intCast, Int.cast_natCast]
        rw [hmap, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_Icc.mpr hk) ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      simp only [Dp, Polynomial.eval_sub, hev1, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ZMod.pow_card_sub_one_eq_one hkz, sub_self]
    have hle : rootsSet.card ≤ Dp.natDegree :=
      (Multiset.card_le_card (Multiset.le_iff_subset rootsSet.nodup |>.mpr hsub)).trans
        (Polynomial.card_roots' Dp)
    omega
  have ha_mid : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → (p : ℤ) ∣ L.coeff j := by
    intro j hj1 hjp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff j) hL_zmod
    simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, if_neg (by omega : j ≠ p - 1), if_neg (by omega : j ≠ 0),
      sub_self] at hc
    exact hc
  have hwilson : (p : ℤ) ∣ (L.coeff 0 + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff 0) hL_zmod
    simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, if_neg (by omega : (0 : ℕ) ≠ p - 1), ↓reduceIte, zero_sub] at hc
    push_cast; rw [hc, neg_add_cancel]
  -- Exact low coefficients `(L.coeff 0, L.coeff 1, L.coeff 2)` in `ℚ` by induction.
  have hlow_coeffs : ∀ n : ℕ,
      let Pn : Polynomial ℚ := ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (k : ℚ))
      let s : ℚ := (-1 : ℚ) ^ n * (Nat.factorial n : ℚ)
      Pn.coeff 0 = s ∧
      Pn.coeff 1 = -s * genHarmonic 1 n ∧
      Pn.coeff 2 = s * (genHarmonic 1 n ^ 2 - genHarmonic 2 n) / 2 := by
    intro n
    induction n with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [genHarmonic, hemp, Finset.prod_empty, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, Polynomial.coeff_one, ↓reduceIte,
        one_ne_zero, mul_zero, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, zero_pow,
        sub_zero, zero_div, and_self]
    | succ m ih =>
      rcases ih with ⟨c0, c1, c2⟩
      set Pm : Polynomial ℚ := ∏ k ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (k : ℚ))
      set sm : ℚ := (-1 : ℚ) ^ m * (Nat.factorial m : ℚ)
      set a : ℚ := ((m + 1 : ℕ) : ℚ)
      have ha_nz : a ≠ 0 := by positivity
      have hu : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      have hH1 : genHarmonic 1 (m + 1) = genHarmonic 1 m + 1 / a := by
        simp only [genHarmonic, hu, Finset.sum_insert hnm, pow_one, a, add_comm]
      have hH2 : genHarmonic 2 (m + 1) = genHarmonic 2 m + 1 / a ^ 2 := by
        simp only [genHarmonic, hu, Finset.sum_insert hnm, a, add_comm]
      have hs1 : (-1 : ℚ) ^ (m + 1) * (Nat.factorial (m + 1) : ℚ) = -a * sm := by
        simp only [sm, a, pow_succ, Nat.factorial_succ]; push_cast; ring
      have hP1 : (∏ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X - Polynomial.C (k : ℚ))) =
          Polynomial.X * Pm - Polynomial.C a * Pm := by
        rw [hu, Finset.prod_insert hnm, sub_mul]
      dsimp only
      rw [hP1, hs1, hH1, hH2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, c0]
        ring
      · rw [Polynomial.coeff_sub, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul]
        simp only [c0, c1]; field_simp; ring
      · rw [Polynomial.coeff_sub, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, c1, c2]
        set ia : ℚ := 1 / a
        set ia2 : ℚ := 1 / a ^ 2
        have h1 : ia * a = 1 := one_div_mul_cancel ha_nz
        have h2 : ia2 * a ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 ha_nz)
        have h3 : ia ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
        apply mul_right_cancel₀ (pow_ne_zero 2 ha_nz)
        linear_combination
          (sm * genHarmonic 1 m * a ^ 2) * h1 + (sm / 2 * a) * h3 - (sm / 2 * a) * h2
  rcases hlow_coeffs (p - 1) with ⟨hc0, hc1, hc2⟩
  have hodd_even : Even (p - 1) := by
    rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩; exact ⟨t, by omega⟩
  set Lq : Polynomial ℚ := L.map (Int.castRingHom ℚ)
  have hLq_eq : Lq = ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (k : ℚ)) := by
    simp only [Lq, L, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Polynomial.map_C, eq_intCast, Int.cast_natCast]
  have hcoeff_cast : ∀ j : ℕ, (L.coeff j : ℚ) = Lq.coeff j := fun j => by
    simp only [Lq, Polynomial.coeff_map, eq_intCast]
  -- 4. Sum `0 = ∑_{x = 1}^{p - 1} Lq.eval x / x ^ 2` over `j = 0, 1, ..., p - 1`.
  have hsum_zero : (0 : ℚ) =
      (L.coeff 0 : ℚ) * genHarmonic 2 (p - 1) +
      (L.coeff 1 : ℚ) * genHarmonic 1 (p - 1) +
      (L.coeff 2 : ℚ) * ((p - 1 : ℕ) : ℚ) +
      (∑ j ∈ Finset.Icc 3 (p - 2),
        (L.coeff j : ℚ) * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (j - 2)) +
      (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (p - 3)) := by
    have h0 : (∑ x ∈ Finset.Icc 1 (p - 1), Lq.eval (x : ℚ) / (x : ℚ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [hLq_eq, Polynomial.eval_prod,
          Finset.prod_eq_zero hx (by simp only [Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, sub_self]), zero_div]
    have hexp_x : ∀ x ∈ Finset.Icc 1 (p - 1),
        Lq.eval (x : ℚ) / (x : ℚ) ^ 2 =
        ∑ j ∈ Finset.range p, (L.coeff j : ℚ) * (x : ℚ) ^ ((j : ℤ) - 2) := by
      intro x hx
      have hxq : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hx; omega)
      rw [Polynomial.eval_eq_sum_range' (n := p) (by rw [hL_monic.natDegree_map, hL_deg]; omega),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hcoeff_cast, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [zpow_sub₀ hxq, zpow_natCast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        div_eq_mul_inv]
    rw [Finset.sum_congr rfl hexp_x, Finset.sum_comm] at h0
    have hpart : Finset.range p =
        insert 0 (insert 1 (insert 2 (insert (p - 1) (Finset.Icc 3 (p - 2))))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have n0 : (0 : ℕ) ∉ insert 1 (insert 2 (insert (p - 1) (Finset.Icc 3 (p - 2)))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have n1 : (1 : ℕ) ∉ insert 2 (insert (p - 1) (Finset.Icc 3 (p - 2))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have n2 : (2 : ℕ) ∉ insert (p - 1) (Finset.Icc 3 (p - 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have np : (p - 1 : ℕ) ∉ Finset.Icc 3 (p - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_insert np] at h0
    simp only [← Finset.mul_sum] at h0
    have t0 : (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (((0 : ℕ) : ℤ) - 2)) =
        genHarmonic 2 (p - 1) :=
      Finset.sum_congr rfl fun x _ => by norm_num [one_div]
    have t1 : (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (((1 : ℕ) : ℤ) - 2)) =
        genHarmonic 1 (p - 1) :=
      Finset.sum_congr rfl fun x _ => by norm_num [one_div]
    have t2 : (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (((2 : ℕ) : ℤ) - 2)) =
        ((p - 1 : ℕ) : ℚ) := by
      simp only [Nat.cast_ofNat, sub_self, zpow_zero, Finset.sum_const, Nat.card_Icc,
        show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, mul_one]
    have tp : (L.coeff (p - 1) : ℚ) *
        (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (((p - 1 : ℕ) : ℤ) - 2)) =
        ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (p - 3) := by
      have hlc : L.coeff (p - 1) = 1 := by rw [← hL_deg]; exact hL_monic.leadingCoeff
      rw [hlc, Int.cast_one, one_mul, show ((p - 1 : ℕ) : ℤ) - 2 = ((p - 3 : ℕ) : ℤ) by omega]
      exact Finset.sum_congr rfl fun x _ => zpow_natCast _ _
    have tmid : (∑ j ∈ Finset.Icc 3 (p - 2),
        (L.coeff j : ℚ) * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ ((j : ℤ) - 2)) =
        ∑ j ∈ Finset.Icc 3 (p - 2),
          (L.coeff j : ℚ) * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (j - 2) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_Icc] at hj
        simp only [show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [t0, t1, t2, tp, tmid] at h0
    linarith
  -- 5. Reduce every term of `hsum_zero` modulo `p ^ 2`.
  have hH2_1 : IsPadicZeroMod p 1 (genHarmonic 2 (p - 1)) := genHarmonic_two_mod_p hp hp5
  have hH1_2 : IsPadicZeroMod p 2 (genHarmonic 1 (p - 1)) := by
    have hw := isPadicZeroMod_mono (by omega : 2 ≤ 3) (genHarmonic_one_add_half_p_two hp hp5)
    have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
      isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
    have hpH2 : IsPadicZeroMod p 2 ((p : ℚ) / 2 * genHarmonic 2 (p - 1)) := by
      rw [show (p : ℚ) / 2 * genHarmonic 2 (p - 1) =
        (2 : ℚ)⁻¹ * ((p : ℚ) * genHarmonic 2 (p - 1)) by ring]
      have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
        simpa only [Int.cast_natCast] using
          isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
      simpa only [zero_add] using isPadicZeroMod_mul hinv2 (isPadicZeroMod_mul hp1 hH2_1)
    simpa only [add_sub_cancel_right] using isPadicZeroMod_sub hw hpH2
  have hmid_2 : IsPadicZeroMod p 2
      (∑ j ∈ Finset.Icc 3 (p - 2),
        (L.coeff j : ℚ) * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (j - 2)) := by
    refine isPadicZeroMod_sum p 2 _ _ fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have ha1 : IsPadicZeroMod p 1 (L.coeff j : ℚ) :=
      isPadicZeroMod_intCast p 1 _ (by simpa only [pow_one] using ha_mid j (by omega) hj.2)
    have hs1 : IsPadicZeroMod p 1 (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (j - 2)) := by
      rw [show (∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (j - 2)) =
        ((∑ x ∈ Finset.Icc 1 (p - 1), (x : ℤ) ^ (j - 2) : ℤ) : ℚ) by push_cast; rfl]
      exact isPadicZeroMod_intCast p 1 _
        (by simpa only [pow_one] using hpow_dvd (j - 2) (by omega) (by omega))
    exact isPadicZeroMod_mul ha1 hs1
  set s0 : ℚ := (L.coeff 0 : ℚ)
  have hs0_eq : s0 = (-1 : ℚ) ^ (p - 1) * (Nat.factorial (p - 1) : ℚ) := by
    simp only [s0, hcoeff_cast, hLq_eq, hc0]
  have hc1' : (L.coeff 1 : ℚ) = -s0 * genHarmonic 1 (p - 1) := by
    rw [hcoeff_cast, hLq_eq, hc1, ← hs0_eq]
  have hc2' : (L.coeff 2 : ℚ) = s0 * (genHarmonic 1 (p - 1) ^ 2 - genHarmonic 2 (p - 1)) / 2 := by
    rw [hcoeff_cast, hLq_eq, hc2, ← hs0_eq]
  have hs0_p1 : IsPadicZeroMod p 1 (s0 + 1) := by
    simpa only [s0, Int.cast_add, Int.cast_one] using
      isPadicZeroMod_intCast p 1 (L.coeff 0 + 1) (by simpa only [pow_one] using hwilson)
  have hs0_0 : IsPadicZeroMod p 0 s0 := isPadicZeroMod_of_int p (L.coeff 0)
  have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
  have hlow_2 : IsPadicZeroMod p 2
      ((s0 * genHarmonic 2 (p - 1) + (L.coeff 1 : ℚ) * genHarmonic 1 (p - 1) +
        (L.coeff 2 : ℚ) * ((p - 1 : ℕ) : ℚ)) - (-(3 / 2 : ℚ) * genHarmonic 2 (p - 1))) := by
    rw [hc1', hc2', Nat.cast_sub hp.pos, Nat.cast_one]
    have hr : (s0 * genHarmonic 2 (p - 1) + -s0 * genHarmonic 1 (p - 1) * genHarmonic 1 (p - 1) +
        s0 * (genHarmonic 1 (p - 1) ^ 2 - genHarmonic 2 (p - 1)) / 2 * ((p : ℚ) - 1)) -
        (-(3 / 2 : ℚ) * genHarmonic 2 (p - 1)) =
        (2 : ℚ)⁻¹ * (3 * (s0 + 1) * genHarmonic 2 (p - 1) -
          s0 * (p : ℚ) * genHarmonic 2 (p - 1) +
          s0 * ((p : ℚ) - 3) * (genHarmonic 1 (p - 1) * genHarmonic 1 (p - 1))) := by ring
    rw [hr]
    have tA : IsPadicZeroMod p 2 (3 * (s0 + 1) * genHarmonic 2 (p - 1)) := by
      rw [mul_assoc]
      simpa only [zero_add] using
        isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) (isPadicZeroMod_mul hs0_p1 hH2_1)
    have tB : IsPadicZeroMod p 2 (s0 * (p : ℚ) * genHarmonic 2 (p - 1)) := by
      rw [mul_assoc]
      have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
        simpa only [Int.cast_natCast] using
          isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
      simpa only [zero_add] using isPadicZeroMod_mul hs0_0 (isPadicZeroMod_mul hp1 hH2_1)
    have tC : IsPadicZeroMod p 2
        (s0 * ((p : ℚ) - 3) * (genHarmonic 1 (p - 1) * genHarmonic 1 (p - 1))) := by
      have hc : IsPadicZeroMod p 0 (s0 * ((p : ℚ) - 3)) :=
        isPadicZeroMod_mul hs0_0
          (isPadicZeroMod_sub (isPadicZeroMod_nat p p) (isPadicZeroMod_ofNat p 3))
      exact isPadicZeroMod_mono (by omega : 2 ≤ 4)
        (by simpa only [zero_add] using isPadicZeroMod_mul hc (isPadicZeroMod_mul hH1_2 hH1_2))
    simpa only [zero_add] using
      isPadicZeroMod_mul hinv2 (isPadicZeroMod_add (isPadicZeroMod_sub tA tB) tC)
  have h32 : IsPadicZeroMod p 2
      (-(3 / 2 : ℚ) * genHarmonic 2 (p - 1) + (p : ℚ) * bernoulli (p - 3)) := by
    have hlin : -(3 / 2 : ℚ) * genHarmonic 2 (p - 1) + (p : ℚ) * bernoulli (p - 3) =
        -((s0 * genHarmonic 2 (p - 1) + (L.coeff 1 : ℚ) * genHarmonic 1 (p - 1) +
            (L.coeff 2 : ℚ) * ((p - 1 : ℕ) : ℚ)) - (-(3 / 2 : ℚ) * genHarmonic 2 (p - 1))) -
        (∑ j ∈ Finset.Icc 3 (p - 2),
          (L.coeff j : ℚ) * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (j - 2)) -
        ((∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (p - 3)) - (p : ℚ) * bernoulli (p - 3)) := by
      simp only [s0]; linarith
    rw [hlin]
    exact isPadicZeroMod_sub (isPadicZeroMod_sub (isPadicZeroMod_neg hlow_2) hmid_2) hSp3
  have hinv3 : IsPadicZeroMod p 0 ((3 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 3 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).2.1
  have hscale : IsPadicZeroMod p 0 (-(2 : ℚ) * (3 : ℚ)⁻¹) :=
    isPadicZeroMod_mul (isPadicZeroMod_neg_ofNat p 2) hinv3
  simpa only [zero_add, show -(2 : ℚ) * (3 : ℚ)⁻¹ *
    (-(3 / 2 : ℚ) * genHarmonic 2 (p - 1) + (p : ℚ) * bernoulli (p - 3)) =
    genHarmonic 2 (p - 1) - 2 / 3 * (p : ℚ) * bernoulli (p - 3) by ring] using
    isPadicZeroMod_mul hscale h32

/-- Jacobsthal block product congruence: for every prime `p ≥ 5` and every `m : ℕ`,
`∏_{r = 0}^{m - 1} ∏_{j = 1}^{p - 1} (1 + r * p / j) ≡
1 - (m * (m^2 - 1) / 6) * p^2 * H_{p - 1}^{(2)} (mod p ^ 4)`. -/
private lemma jacobsthal_factorial_ratio {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    IsPadicZeroMod p 4
      ((∏ r ∈ Finset.range m, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (r : ℚ) * (p : ℚ) / (j : ℚ))) -
        (1 - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6) * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  have hp2H2 : IsPadicZeroMod p 3 ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) :=
    isPadicZeroMod_mul (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1)
      (genHarmonic_two_mod_p hp hp5)
  have hsingle : ∀ r : ℕ, IsPadicZeroMod p 4
      ((∏ j ∈ Finset.Icc 1 (p - 1), (1 + (r : ℚ) * (p : ℚ) / (j : ℚ))) -
        (1 - ((r : ℚ) * ((r : ℚ) + 1) / 2) * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
    intro r
    have hpr := prod_one_add_mod_p4 hp hp5 (p - 1) (fun j => (r : ℚ) * (p : ℚ) / (j : ℚ))
      fun j hj => by
        rw [Finset.mem_Icc] at hj
        have h1j : IsPadicZeroMod p 1 ((p : ℚ) / (j : ℚ)) := by
          simpa only [pow_one] using isPadicZeroMod_q_div_nat (a := 1) hp j hj.1
            (by rw [pow_one]; omega)
        rw [mul_div_assoc]
        simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_nat p r) h1j
    have hs1 : (∑ j ∈ Finset.Icc 1 (p - 1), (r : ℚ) * (p : ℚ) / (j : ℚ)) =
        (r : ℚ) * (p : ℚ) * genHarmonic 1 (p - 1) := by
      unfold genHarmonic; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs2 : (∑ j ∈ Finset.Icc 1 (p - 1), ((r : ℚ) * (p : ℚ) / (j : ℚ)) ^ 2) =
        (r : ℚ) ^ 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1) := by
      unfold genHarmonic; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs3 : (∑ j ∈ Finset.Icc 1 (p - 1), ((r : ℚ) * (p : ℚ) / (j : ℚ)) ^ 3) =
        (r : ℚ) ^ 3 * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1) := by
      unfold genHarmonic; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [hs1, hs2, hs3] at hpr
    set s1 : ℚ := (r : ℚ) * (p : ℚ) * genHarmonic 1 (p - 1)
    set s2 : ℚ := (r : ℚ) ^ 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)
    set s3 : ℚ := (r : ℚ) ^ 3 * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1)
    have hs1_diff : IsPadicZeroMod p 4
        (s1 + (r : ℚ) / 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) := by
      have hw := genHarmonic_one_add_half_p_two hp hp5
      have hrp : IsPadicZeroMod p 1 ((r : ℚ) * (p : ℚ)) := by
        simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_nat p r) hp1
      simpa only [s1, show (r : ℚ) * (p : ℚ) *
        (genHarmonic 1 (p - 1) + (p : ℚ) / 2 * genHarmonic 2 (p - 1)) =
        s1 + (r : ℚ) / 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1) by simp only [s1]; ring] using
        isPadicZeroMod_mul hrp hw
    have hs1_3 : IsPadicZeroMod p 3 s1 := by
      have hhalf : IsPadicZeroMod p 3 ((r : ℚ) / 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) := by
        have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
          isPadicZeroMod_inv_of_coprime p 2 (by norm_num)
            (coprime_prime_of_ge5 hp hp5).1
        rw [show (r : ℚ) / 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1) =
          (r : ℚ) * (2 : ℚ)⁻¹ * ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) by ring]
        simpa only [zero_add] using isPadicZeroMod_mul
          (isPadicZeroMod_mul (isPadicZeroMod_nat p r) hinv2) hp2H2
      simpa only [add_sub_cancel_right] using
        isPadicZeroMod_sub (isPadicZeroMod_mono (by omega) hs1_diff) hhalf
    have hs2_3 : IsPadicZeroMod p 3 s2 := by
      simp only [s2, mul_assoc]
      have hr2 : IsPadicZeroMod p 0 ((r : ℚ) ^ 2) := by
        simpa only [← sq, zero_add] using
          isPadicZeroMod_mul (isPadicZeroMod_nat p r) (isPadicZeroMod_nat p r)
      simpa only [zero_add] using isPadicZeroMod_mul hr2 hp2H2
    have hs3_4 : IsPadicZeroMod p 4 s3 := by
      simp only [s3, mul_assoc]
      have hp3 : IsPadicZeroMod p 3 ((p : ℚ) ^ 3) := by
        simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hp1
      have hr3 : IsPadicZeroMod p 0 ((r : ℚ) ^ 3) := by
        simpa only [show 3 * 0 = 0 from rfl] using isPadicZeroMod_pow 3 (isPadicZeroMod_nat p r)
      simpa only [zero_add] using
        isPadicZeroMod_mul hr3 (isPadicZeroMod_mul hp3 (genHarmonic_three_mod_p hp hp5))
    have hinv6 : IsPadicZeroMod p 0 ((6 : ℚ)⁻¹) :=
      isPadicZeroMod_inv_of_coprime p 6 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).2.2
    have hrem : IsPadicZeroMod p 4
        ((1 + s1 + (s1 ^ 2 - s2) / 2 + (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6) -
          (1 - ((r : ℚ) * ((r : ℚ) + 1) / 2) * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
      have hrw : (1 + s1 + (s1 ^ 2 - s2) / 2 + (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) / 6) -
          (1 - ((r : ℚ) * ((r : ℚ) + 1) / 2) * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) =
          (s1 + (r : ℚ) / 2 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) +
          (6 : ℚ)⁻¹ * (3 * s1 ^ 2 + s1 ^ 3 - 3 * s1 * s2 + 2 * s3) := by
        simp only [s2]; ring
      rw [hrw]
      refine isPadicZeroMod_add hs1_diff ?_
      have p1 : IsPadicZeroMod p 4 (3 * s1 ^ 2) := by
        have hsq : IsPadicZeroMod p 6 (s1 ^ 2) := by rw [sq]; exact isPadicZeroMod_mul hs1_3 hs1_3
        exact isPadicZeroMod_mono (by omega : 4 ≤ 6)
          (by simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) hsq)
      have p2 : IsPadicZeroMod p 4 (s1 ^ 3) := isPadicZeroMod_mono (by omega : 4 ≤ 9)
        (by simpa only [show 3 * 3 = 9 from rfl] using isPadicZeroMod_pow 3 hs1_3)
      have p3 : IsPadicZeroMod p 4 (3 * s1 * s2) := isPadicZeroMod_mono (by omega : 4 ≤ 6)
        (by rw [mul_assoc]; simpa only [zero_add] using
          isPadicZeroMod_mul (isPadicZeroMod_ofNat p 3) (isPadicZeroMod_mul hs1_3 hs2_3))
      have p4 : IsPadicZeroMod p 4 (2 * s3) := by
        simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 2) hs3_4
      simpa only [zero_add] using isPadicZeroMod_mul hinv6
        (isPadicZeroMod_add (isPadicZeroMod_sub (isPadicZeroMod_add p1 p2) p3) p4)
    simpa only [sub_add_sub_cancel] using isPadicZeroMod_add hpr hrem
  have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
  have hinv6 : IsPadicZeroMod p 0 ((6 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 6 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).2.2
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_mul, zero_div, sub_zero,
      sub_self]
    exact isPadicZeroMod_zero p 4
  | succ k ih =>
    rw [Finset.prod_range_succ]
    set P : ℚ := ∏ r ∈ Finset.range k,
      ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (r : ℚ) * (p : ℚ) / (j : ℚ))
    set u : ℚ := ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (k : ℚ) * (p : ℚ) / (j : ℚ))
    set H : ℚ := (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)
    set ck : ℚ := (k : ℚ) * ((k : ℚ) ^ 2 - 1) / 6
    set dk : ℚ := (k : ℚ) * ((k : ℚ) + 1) / 2
    have hck0 : IsPadicZeroMod p 0 ck := by
      rw [show ck = (6 : ℚ)⁻¹ * (((k : ℤ) * ((k : ℤ) ^ 2 - 1) : ℤ) : ℚ) by
        simp only [ck]; push_cast; ring]
      exact isPadicZeroMod_mul hinv6 (isPadicZeroMod_of_int p _)
    have hdk0 : IsPadicZeroMod p 0 dk := by
      rw [show dk = (2 : ℚ)⁻¹ * (((k : ℤ) * ((k : ℤ) + 1) : ℤ) : ℚ) by
        simp only [dk]; push_cast; ring]
      exact isPadicZeroMod_mul hinv2 (isPadicZeroMod_of_int p _)
    have hu_mod : IsPadicZeroMod p 4 (u - (1 - dk * H)) := by
      simpa only [u, dk, H, mul_assoc] using hsingle k
    have hP_mod : IsPadicZeroMod p 4 (P - (1 - ck * H)) := by
      simpa only [P, ck, H, mul_assoc] using ih
    have hP0 : IsPadicZeroMod p 0 P := by
      have h1 : IsPadicZeroMod p 0 (1 - ck * H) := isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul hck0 (isPadicZeroMod_mono (Nat.zero_le 3) hp2H2))
      simpa only [sub_add_cancel] using
        isPadicZeroMod_add (isPadicZeroMod_mono (by omega) hP_mod) h1
    have hu_rhs0 : IsPadicZeroMod p 0 (1 - dk * H) :=
      isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul hdk0 (isPadicZeroMod_mono (Nat.zero_le 3) hp2H2))
    have hhr : P * u - (1 - (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) ^ 2 - 1) / 6) *
        (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) =
        P * (u - (1 - dk * H)) + (P - (1 - ck * H)) * (1 - dk * H) + (ck * dk) * (H * H) := by
      simp only [ck, dk, H]; push_cast; ring
    rw [hhr]
    have t1 : IsPadicZeroMod p 4 (P * (u - (1 - dk * H))) := by
      simpa only [zero_add] using isPadicZeroMod_mul hP0 hu_mod
    have t2 : IsPadicZeroMod p 4 ((P - (1 - ck * H)) * (1 - dk * H)) := by
      simpa only [add_zero] using isPadicZeroMod_mul hP_mod hu_rhs0
    have t3 : IsPadicZeroMod p 4 ((ck * dk) * (H * H)) := isPadicZeroMod_mono (by omega : 4 ≤ 6)
      (by simpa only [zero_add] using
        isPadicZeroMod_mul (isPadicZeroMod_mul hck0 hdk0) (isPadicZeroMod_mul hp2H2 hp2H2))
    exact isPadicZeroMod_add (isPadicZeroMod_add t1 t2) t3

/-- Exact factorial decomposition `(m * p)! = p^m * m! * ((p - 1)!)^m * ∏_{r < m} u(r)`. -/
private lemma factorial_mul_prime_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (Nat.factorial (m * p) : ℚ) =
      (p : ℚ) ^ m * (Nat.factorial m : ℚ) * (Nat.factorial (p - 1) : ℚ) ^ m *
        ∏ r ∈ Finset.range m, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (r : ℚ) * (p : ℚ) / (j : ℚ)) := by
  have hp1 : 1 ≤ p := hp.pos
  induction m with
  | zero =>
    simp only [zero_mul, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Finset.range_zero,
      Finset.prod_empty]
  | succ k ih =>
    have hblock : ∀ t : ℕ, t ≤ p - 1 →
        (Nat.factorial (k * p + t) : ℚ) =
          (Nat.factorial (k * p) : ℚ) * (Nat.factorial t : ℚ) *
            ∏ j ∈ Finset.Icc 1 t, (1 + (k : ℚ) * (p : ℚ) / (j : ℚ)) := by
      intro t _
      induction t with
      | zero =>
        rw [Finset.Icc_eq_empty (by omega)]
        simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Finset.prod_empty]
      | succ s ihs =>
        have hu : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : s + 1 ∉ Finset.Icc 1 s := by simp only [Finset.mem_Icc]; omega
        rw [show k * p + (s + 1) = (k * p + s) + 1 by omega, Nat.factorial_succ,
          Nat.cast_mul, ihs (by omega), hu, Finset.prod_insert hnm, Nat.factorial_succ]
        have hs1 : ((s : ℚ) + 1) ≠ 0 := by positivity
        push_cast; field_simp; ring
    have htop : (Nat.factorial ((k + 1) * p) : ℚ) =
        ((k + 1 : ℕ) : ℚ) * (p : ℚ) * (Nat.factorial (k * p + (p - 1)) : ℚ) := by
      rw [show (k + 1) * p = (k * p + (p - 1)) + 1 by rw [add_mul, one_mul]; omega,
        Nat.factorial_succ]
      have hc : (k : ℚ) * (p : ℚ) + ((p - 1 : ℕ) : ℚ) + 1 = ((k : ℚ) + 1) * (p : ℚ) := by
        rw [Nat.cast_sub hp1]; push_cast; ring
      push_cast
      linear_combination (Nat.factorial (k * p + (p - 1)) : ℚ) * hc
    rw [htop, hblock (p - 1) le_rfl, ih, Finset.prod_range_succ, Nat.factorial_succ,
      pow_succ, pow_succ]
    push_cast; ring

/-- Jacobsthal binomial congruences modulo `p ^ 4` (`p ≥ 5` prime):
1. `C(a * p, b * p) ≡ C(a, b) * (1 - a * b * (a - b) / 2 * p^2 * H_{p - 1}^{(2)}) (mod p ^ 4)`;
2. `C((n + j) * p - 1, j * p) ≡ C(n - 1 + j, j) * (1 - n * j * (n + j) / 2 * p^2 * H_{p - 1}^{(2)})
   (mod p ^ 4)` for `n ≥ 1`. -/
private lemma jacobsthal_choose_mod_p4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ)
    (hba : b ≤ a) :
    IsPadicZeroMod p 4
      ((Nat.choose (a * p) (b * p) : ℚ) -
        (Nat.choose a b : ℚ) *
          (1 - ((a : ℚ) * (b : ℚ) * ((a - b : ℕ) : ℚ) / 2) *
            (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
  let U : ℕ → ℚ := fun m =>
    ∏ r ∈ Finset.range m, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (r : ℚ) * (p : ℚ) / (j : ℚ))
  let g : ℕ → ℚ := fun m => (m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6
  set c : ℕ := a - b
  have hratio : (Nat.choose (a * p) (b * p) : ℚ) =
      (Nat.choose a b : ℚ) * (U a / (U b * U c)) := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hba)
    rw [show a * p - b * p = c * p by simp only [c, Nat.sub_mul]] at hf1
    have hf1q : (Nat.choose (a * p) (b * p) : ℚ) *
        (Nat.factorial (b * p) : ℚ) * (Nat.factorial (c * p) : ℚ) =
        (Nat.factorial (a * p) : ℚ) := by exact_mod_cast hf1
    have hf2q : (Nat.choose a b : ℚ) * (Nat.factorial b : ℚ) * (Nat.factorial c : ℚ) =
        (Nat.factorial a : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba
    have hUpos : ∀ m : ℕ, 0 < U m := fun m =>
      Finset.prod_pos fun r _ => Finset.prod_pos fun j hj => by
        rw [Finset.mem_Icc] at hj; positivity
    have hUbnz : U b ≠ 0 := (hUpos b).ne'
    have hUcnz : U c ≠ 0 := (hUpos c).ne'
    have hfnz : ∀ m : ℕ, (Nat.factorial m : ℚ) ≠ 0 :=
      fun m => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpnz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hbc : b + c = a := by omega
    rw [factorial_mul_prime_eq hp a, factorial_mul_prime_eq hp b,
      factorial_mul_prime_eq hp c, ← hf2q] at hf1q
    have hpa : (p : ℚ) ^ a = (p : ℚ) ^ b * (p : ℚ) ^ c := by rw [← pow_add, hbc]
    have hfa : (Nat.factorial (p - 1) : ℚ) ^ a =
        (Nat.factorial (p - 1) : ℚ) ^ b * (Nat.factorial (p - 1) : ℚ) ^ c := by
      rw [← pow_add, hbc]
    change (Nat.choose (a * p) (b * p) : ℚ) * _ * _ =
      _ * U a at hf1q
    rw [hpa, hfa] at hf1q
    have hfb := hfnz b
    have hfc := hfnz c
    have hfp1 := hfnz (p - 1)
    have hcancel : ((p : ℚ) ^ b * (p : ℚ) ^ c * (Nat.factorial b : ℚ) * (Nat.factorial c : ℚ) *
        (Nat.factorial (p - 1) : ℚ) ^ b * (Nat.factorial (p - 1) : ℚ) ^ c) *
        ((Nat.choose (a * p) (b * p) : ℚ) * (U b * U c) - (Nat.choose a b : ℚ) * U a) = 0 := by
      linarith
    have hpref_nz : (p : ℚ) ^ b * (p : ℚ) ^ c * (Nat.factorial b : ℚ) * (Nat.factorial c : ℚ) *
        (Nat.factorial (p - 1) : ℚ) ^ b * (Nat.factorial (p - 1) : ℚ) ^ c ≠ 0 := by positivity
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hpref_nz)
    field_simp; linarith
  rw [hratio, ← mul_sub]
  set H : ℚ := (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  have hH3 : IsPadicZeroMod p 3 H :=
    isPadicZeroMod_mul (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1)
      (genHarmonic_two_mod_p hp hp5)
  have hinv6 : IsPadicZeroMod p 0 ((6 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 6 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).2.2
  have hg0 : ∀ m : ℕ, IsPadicZeroMod p 0 (g m) := fun m => by
    rw [show g m = (6 : ℚ)⁻¹ * (((m : ℤ) * ((m : ℤ) ^ 2 - 1) : ℤ) : ℚ) by
      simp only [g]; push_cast; ring]
    exact isPadicZeroMod_mul hinv6 (isPadicZeroMod_of_int p _)
  have hUmod : ∀ m : ℕ, IsPadicZeroMod p 4 (U m - (1 - g m * H)) := fun m => by
    simpa only [U, g, H, mul_assoc] using jacobsthal_factorial_ratio hp hp5 m
  have hUinv : ∀ m : ℕ, IsPadicZeroMod p 0 ((U m)⁻¹) := fun m => by
    have h1 : IsPadicZeroMod p 1 (U m - 1) := by
      have ha := isPadicZeroMod_mono (by omega : 1 ≤ 4) (hUmod m)
      have hb : IsPadicZeroMod p 1 (g m * H) := by
        simpa only [zero_add] using
          isPadicZeroMod_mul (hg0 m) (isPadicZeroMod_mono (by omega : 1 ≤ 3) hH3)
      simpa only [show U m - (1 - g m * H) - g m * H = U m - 1 by ring] using
        isPadicZeroMod_sub ha hb
    rw [show U m = 1 + (U m - 1) by ring]
    exact isPadicZeroMod_inv_one_add p hp h1
  have hUpos : ∀ m : ℕ, U m ≠ 0 := fun m =>
    (Finset.prod_pos fun r _ => Finset.prod_pos fun j hj => by
      rw [Finset.mem_Icc] at hj; positivity).ne'
  have hUbc : IsPadicZeroMod p 4 (U b * U c - (1 - (g b + g c) * H)) := by
    have hUb0 : IsPadicZeroMod p 0 (U b) := by
      simpa only [sub_add_cancel] using isPadicZeroMod_add
        (isPadicZeroMod_mono (Nat.zero_le 4) (hUmod b))
        (isPadicZeroMod_sub (isPadicZeroMod_one p)
          (isPadicZeroMod_mul (hg0 b) (isPadicZeroMod_mono (Nat.zero_le 3) hH3)))
    have hrc0 : IsPadicZeroMod p 0 (1 - g c * H) :=
      isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul (hg0 c) (isPadicZeroMod_mono (Nat.zero_le 3) hH3))
    rw [show U b * U c - (1 - (g b + g c) * H) =
      U b * (U c - (1 - g c * H)) + (U b - (1 - g b * H)) * (1 - g c * H) +
        (g b * g c) * (H * H) by ring]
    have t1 : IsPadicZeroMod p 4 (U b * (U c - (1 - g c * H))) := by
      simpa only [zero_add] using isPadicZeroMod_mul hUb0 (hUmod c)
    have t2 : IsPadicZeroMod p 4 ((U b - (1 - g b * H)) * (1 - g c * H)) := by
      simpa only [add_zero] using isPadicZeroMod_mul (hUmod b) hrc0
    have t3 : IsPadicZeroMod p 4 ((g b * g c) * (H * H)) := isPadicZeroMod_mono (by omega : 4 ≤ 6)
      (by simpa only [zero_add] using
        isPadicZeroMod_mul (isPadicZeroMod_mul (hg0 b) (hg0 c)) (isPadicZeroMod_mul hH3 hH3))
    exact isPadicZeroMod_add (isPadicZeroMod_add t1 t2) t3
  have hg_diff : g a - (g b + g c) = (a : ℚ) * (b : ℚ) * (c : ℚ) / 2 := by
    have hac : (c : ℚ) = (a : ℚ) - (b : ℚ) := Nat.cast_sub hba
    simp only [g, hac]; ring
  set d : ℚ := (a : ℚ) * (b : ℚ) * (c : ℚ) / 2
  have hd0 : IsPadicZeroMod p 0 d := by
    rw [← hg_diff]; exact isPadicZeroMod_sub (hg0 a) (isPadicZeroMod_add (hg0 b) (hg0 c))
  have hquot : IsPadicZeroMod p 4 (U a / (U b * U c) - (1 - d * H)) := by
    have h1 := hUpos b
    have h2 := hUpos c
    have hr : U a / (U b * U c) - (1 - d * H) =
        ((U b)⁻¹ * (U c)⁻¹) *
          ((U a - (1 - g a * H)) - (U b * U c - (1 - (g b + g c) * H)) * (1 - d * H) -
            (d * (g b + g c)) * (H * H)) := by
      have : g a = g b + g c + d := by linarith
      rw [this]; field_simp; ring
    rw [hr]
    have h1d : IsPadicZeroMod p 0 (1 - d * H) :=
      isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul hd0 (isPadicZeroMod_mono (Nat.zero_le 3) hH3))
    have t2 : IsPadicZeroMod p 4 ((U b * U c - (1 - (g b + g c) * H)) * (1 - d * H)) := by
      simpa only [add_zero] using isPadicZeroMod_mul hUbc h1d
    have t3 : IsPadicZeroMod p 4 ((d * (g b + g c)) * (H * H)) :=
      isPadicZeroMod_mono (by omega : 4 ≤ 6) (by
        simpa only [zero_add] using
          isPadicZeroMod_mul (isPadicZeroMod_mul hd0 (isPadicZeroMod_add (hg0 b) (hg0 c)))
            (isPadicZeroMod_mul hH3 hH3))
    simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_mul (hUinv b) (hUinv c))
      (isPadicZeroMod_sub (isPadicZeroMod_sub (hUmod a) t2) t3)
  simpa only [d, H, c, mul_assoc, zero_add] using
    isPadicZeroMod_mul (by simpa only [Int.cast_natCast] using
      isPadicZeroMod_of_int p (Nat.choose a b)) hquot

private lemma jacobsthal_choose_sub_one_mod_p4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (n j : ℕ) (hn : 1 ≤ n) :
    IsPadicZeroMod p 4
      ((Nat.choose ((n + j) * p - 1) (j * p) : ℚ) -
        (Nat.choose (n - 1 + j) j : ℚ) *
          (1 - ((n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) / 2) *
            (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
  -- Express `(n + j) * C((n + j) * p - 1, j * p) = n * C((n + j) * p, j * p)` via `U`, which
  -- applies uniformly even when `p ∣ (n + j)`.
  have hrel : (Nat.choose ((n + j) * p - 1) (j * p) : ℚ) * ((n + j : ℕ) : ℚ) =
      (Nat.choose ((n + j) * p) (j * p) : ℚ) * (n : ℚ) := by
    have h := Nat.add_one_mul_choose_eq ((n + j) * p - 1) (n * p - 1)
    have hp1 : 1 ≤ p := hp.pos
    have hnpos : 1 ≤ n * p := Nat.mul_pos (by omega) hp.pos
    have hnjpos : 1 ≤ (n + j) * p := Nat.mul_pos (by omega) hp.pos
    rw [show (n + j) * p - 1 + 1 = (n + j) * p by omega,
      show n * p - 1 + 1 = n * p by omega] at h
    have hs1 : Nat.choose ((n + j) * p) (n * p) = Nat.choose ((n + j) * p) (j * p) := by
      rw [← Nat.choose_symm (by nlinarith : j * p ≤ (n + j) * p),
        show (n + j) * p - j * p = n * p by rw [add_mul, Nat.add_sub_cancel]]
    have hs2 : Nat.choose ((n + j) * p - 1) (n * p - 1) =
        Nat.choose ((n + j) * p - 1) (j * p) := by
      have hle_jp : j * p ≤ (n + j) * p - 1 := by rw [add_mul]; omega
      rw [← Nat.choose_symm hle_jp,
        show (n + j) * p - 1 - j * p = n * p - 1 by rw [add_mul]; omega]
    rw [hs1, hs2] at h
    have hq : ((n + j : ℕ) : ℚ) * (p : ℚ) * (Nat.choose ((n + j) * p - 1) (j * p) : ℚ) =
        (Nat.choose ((n + j) * p) (j * p) : ℚ) * ((n : ℚ) * (p : ℚ)) := by
      have : (((n + j) * p : ℕ) : ℚ) * (Nat.choose ((n + j) * p - 1) (j * p) : ℚ) =
          (Nat.choose ((n + j) * p) (j * p) : ℚ) * ((n * p : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at this ⊢; linarith
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linarith)
  -- Express directly via `U (n + j - 1) * u(n + j - 1) = U (n + j)` so NO division by `n + j`.
  let U : ℕ → ℚ := fun m =>
    ∏ r ∈ Finset.range m, ∏ i ∈ Finset.Icc 1 (p - 1), (1 + (r : ℚ) * (p : ℚ) / (i : ℚ))
  have hdirect : (Nat.choose ((n + j) * p - 1) (j * p) : ℚ) =
      (Nat.choose (n - 1 + j) j : ℚ) * (U (n + j) / (U j * U n)) := by
    have hcs : (Nat.choose (n + j) j : ℚ) * (n : ℚ) =
        (Nat.choose (n - 1 + j) j : ℚ) * ((n + j : ℕ) : ℚ) := by
      have hq : (n : ℚ) * (Nat.choose (n + j) j : ℚ) =
          ((n : ℚ) + (j : ℚ)) * (Nat.choose (n - 1 + j) j : ℚ) := by
        exact_mod_cast choose_upper_step_int n j hn
      push_cast; linarith
    have hnj_nz : ((n + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n + j ≠ 0)
    have hratio : (Nat.choose ((n + j) * p) (j * p) : ℚ) =
        (Nat.choose (n + j) j : ℚ) * (U (n + j) / (U j * U n)) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial
        (by nlinarith : j * p ≤ (n + j) * p)
      rw [show (n + j) * p - j * p = n * p by rw [add_mul, Nat.add_sub_cancel]] at hf1
      have hf1q : (Nat.choose ((n + j) * p) (j * p) : ℚ) *
          (Nat.factorial (j * p) : ℚ) * (Nat.factorial (n * p) : ℚ) =
          (Nat.factorial ((n + j) * p) : ℚ) := by exact_mod_cast hf1
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n + j)
      rw [show n + j - j = n by omega] at hf2
      have hf2q : (Nat.choose (n + j) j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial n : ℚ) =
          (Nat.factorial (n + j) : ℚ) := by exact_mod_cast hf2
      rw [factorial_mul_prime_eq hp (n + j), factorial_mul_prime_eq hp j,
        factorial_mul_prime_eq hp n, ← hf2q] at hf1q
      change _ = _ * U (n + j) at hf1q
      have hUpos : ∀ m : ℕ, 0 < U m := fun m =>
        Finset.prod_pos fun r _ => Finset.prod_pos fun i hi => by
          rw [Finset.mem_Icc] at hi; positivity
      have hUb := (hUpos j).ne'
      have hUn := (hUpos n).ne'
      have hpref : (0 : ℚ) < (p : ℚ) ^ (n + j) * (Nat.factorial j : ℚ) * (Nat.factorial n : ℚ) *
          (Nat.factorial (p - 1) : ℚ) ^ (n + j) := by
        have := Nat.factorial_pos j; have := Nat.factorial_pos n
        have := Nat.factorial_pos (p - 1); have := hp.pos; positivity
      rw [pow_add (p : ℚ) n j, pow_add (Nat.factorial (p - 1) : ℚ) n j] at hf1q hpref
      change (Nat.choose ((n + j) * p) (j * p) : ℚ) *
          ((p : ℚ) ^ j * (Nat.factorial j : ℚ) * (Nat.factorial (p - 1) : ℚ) ^ j * U j) *
          ((p : ℚ) ^ n * (Nat.factorial n : ℚ) * (Nat.factorial (p - 1) : ℚ) ^ n * U n) = _ at hf1q
      have heq : (Nat.choose ((n + j) * p) (j * p) : ℚ) * (U j * U n) =
          (Nat.choose (n + j) j : ℚ) * U (n + j) :=
        mul_left_cancel₀ hpref.ne' (by linarith)
      field_simp; linarith
    apply mul_right_cancel₀ hnj_nz
    rw [hrel, hratio]
    calc
      (Nat.choose (n + j) j : ℚ) * (U (n + j) / (U j * U n)) * (n : ℚ)
          = ((Nat.choose (n + j) j : ℚ) * (n : ℚ)) * (U (n + j) / (U j * U n)) := by ring
      _ = (Nat.choose (n - 1 + j) j : ℚ) * (U (n + j) / (U j * U n)) * ((n + j : ℕ) : ℚ) := by
          rw [hcs]; ring
  -- Evaluate `U (n + j) / (U j * U n)` modulo `p ^ 4` even when `p ∣ C(n + j, j)`.
  -- Better: get `U (n + j) / (U j * U n)` directly via the same 10-line estimate.
  have hjac := jacobsthal_choose_mod_p4 hp hp5 (n + j) j (by omega)
  rw [show n + j - j = n by omega] at hjac
  have _ := hjac
  rw [hdirect, ← mul_sub]
  suffices hUquot : IsPadicZeroMod p 4
      (U (n + j) / (U j * U n) -
        (1 - ((n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) / 2) *
          (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) by
    simpa only [zero_add] using
      isPadicZeroMod_mul (by simpa only [Int.cast_natCast] using
        isPadicZeroMod_of_int p (Nat.choose (n - 1 + j) j)) hUquot
  set H : ℚ := (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  have hH3 : IsPadicZeroMod p 3 H :=
    isPadicZeroMod_mul (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1)
      (genHarmonic_two_mod_p hp hp5)
  let g : ℕ → ℚ := fun m => (m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6
  have hinv6 : IsPadicZeroMod p 0 ((6 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 6 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).2.2
  have hg0 : ∀ m : ℕ, IsPadicZeroMod p 0 (g m) := fun m => by
    rw [show g m = (6 : ℚ)⁻¹ * (((m : ℤ) * ((m : ℤ) ^ 2 - 1) : ℤ) : ℚ) by
      simp only [g]; push_cast; ring]
    exact isPadicZeroMod_mul hinv6 (isPadicZeroMod_of_int p _)
  have hUm : ∀ m : ℕ, IsPadicZeroMod p 4 (U m - (1 - g m * H)) := fun m => by
    simpa only [U, g, H, mul_assoc] using jacobsthal_factorial_ratio hp hp5 m
  have hUi : ∀ m : ℕ, IsPadicZeroMod p 0 ((U m)⁻¹) := fun m => by
    have h1 : IsPadicZeroMod p 1 (U m - 1) := by
      have ha : IsPadicZeroMod p 1 (U m - (1 - g m * H)) :=
        isPadicZeroMod_mono (by omega : 1 ≤ 4) (hUm m)
      have hb : IsPadicZeroMod p 1 (g m * H) := by
        simpa only [zero_add] using
          isPadicZeroMod_mul (hg0 m) (isPadicZeroMod_mono (by omega : 1 ≤ 3) hH3)
      convert isPadicZeroMod_sub ha hb using 1
      ring
    rw [show U m = 1 + (U m - 1) by ring]
    exact isPadicZeroMod_inv_one_add p hp h1
  have hUnz : ∀ m : ℕ, U m ≠ 0 := fun m =>
    (Finset.prod_pos fun r _ => Finset.prod_pos fun i hi => by
      rw [Finset.mem_Icc] at hi; positivity).ne'
  set d : ℚ := (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) / 2
  have hgd : g (n + j) = g j + g n + d := by simp only [g, d]; push_cast; ring
  have hd0 : IsPadicZeroMod p 0 d := by
    rw [show d = g (n + j) - (g j + g n) by linarith]
    exact isPadicZeroMod_sub (hg0 (n + j)) (isPadicZeroMod_add (hg0 j) (hg0 n))
  have hU0 : ∀ m : ℕ, IsPadicZeroMod p 0 (U m) := fun m => by
    simpa only [sub_add_cancel] using isPadicZeroMod_add
      (isPadicZeroMod_mono (Nat.zero_le 4) (hUm m))
      (isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul (hg0 m) (isPadicZeroMod_mono (Nat.zero_le 3) hH3)))
  have hUjn : IsPadicZeroMod p 4 (U j * U n - (1 - (g j + g n) * H)) := by
    rw [show U j * U n - (1 - (g j + g n) * H) =
      U j * (U n - (1 - g n * H)) + (U j - (1 - g j * H)) * (1 - g n * H) +
        (g j * g n) * (H * H) by ring]
    have t1 : IsPadicZeroMod p 4 (U j * (U n - (1 - g n * H))) := by
      simpa only [zero_add] using isPadicZeroMod_mul (hU0 j) (hUm n)
    have t2 : IsPadicZeroMod p 4 ((U j - (1 - g j * H)) * (1 - g n * H)) := by
      simpa only [add_zero] using isPadicZeroMod_mul (hUm j)
        (isPadicZeroMod_sub (isPadicZeroMod_one p)
          (isPadicZeroMod_mul (hg0 n) (isPadicZeroMod_mono (Nat.zero_le 3) hH3)))
    have t3 : IsPadicZeroMod p 4 ((g j * g n) * (H * H)) := isPadicZeroMod_mono (by omega : 4 ≤ 6)
      (by simpa only [zero_add] using
        isPadicZeroMod_mul (isPadicZeroMod_mul (hg0 j) (hg0 n)) (isPadicZeroMod_mul hH3 hH3))
    exact isPadicZeroMod_add (isPadicZeroMod_add t1 t2) t3
  have hj_nz := hUnz j
  have hn_nz := hUnz n
  have hr : U (n + j) / (U j * U n) - (1 - d * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) =
      ((U j)⁻¹ * (U n)⁻¹) *
        ((U (n + j) - (1 - g (n + j) * H)) - (U j * U n - (1 - (g j + g n) * H)) * (1 - d * H) -
          (d * (g j + g n)) * (H * H)) := by
    simp only [H]; rw [hgd]; field_simp; ring
  rw [hr]
  have t2 : IsPadicZeroMod p 4 ((U j * U n - (1 - (g j + g n) * H)) * (1 - d * H)) := by
    simpa only [add_zero] using isPadicZeroMod_mul hUjn
      (isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul hd0 (isPadicZeroMod_mono (Nat.zero_le 3) hH3)))
  have t3 : IsPadicZeroMod p 4 ((d * (g j + g n)) * (H * H)) :=
    isPadicZeroMod_mono (by omega : 4 ≤ 6) (by
      simpa only [zero_add] using
        isPadicZeroMod_mul (isPadicZeroMod_mul hd0 (isPadicZeroMod_add (hg0 j) (hg0 n)))
          (isPadicZeroMod_mul hH3 hH3))
  simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_mul (hUi j) (hUi n))
    (isPadicZeroMod_sub (isPadicZeroMod_sub (hUm (n + j)) t2) t3)

/-- First-order product expansion `∏_{t = 1}^L (1 + c * p / t) ≡ 1 + c * p * H_L (mod p ^ 2)`
for every prime `p`, integer `c : ℤ`, and `L < p`. -/
private lemma prod_one_add_cp_mod_p2 {p : ℕ} (hp : p.Prime) (c : ℤ) (L : ℕ) (hL : L < p) :
    IsPadicZeroMod p 2
      ((∏ t ∈ Finset.Icc 1 L, (1 + (c : ℚ) * (p : ℚ) / (t : ℚ))) -
        (1 + (c : ℚ) * (p : ℚ) * genHarmonic 1 L)) := by
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  induction L with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [genHarmonic, hemp, Finset.prod_empty, Finset.sum_empty, mul_zero, add_zero, sub_self]
    exact isPadicZeroMod_zero p 2
  | succ m ih =>
    have hu : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have hH : genHarmonic 1 (m + 1) = genHarmonic 1 m + 1 / ((m + 1 : ℕ) : ℚ) := by
      simp only [genHarmonic, hu, Finset.sum_insert hnm, pow_one, add_comm]
    rw [hu, Finset.prod_insert hnm, hH]
    set u : ℚ := (c : ℚ) * (p : ℚ) / ((m + 1 : ℕ) : ℚ)
    have hu1 : IsPadicZeroMod p 1 u := by
      have h1 : IsPadicZeroMod p 1 ((p : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
        simpa only [pow_one] using isPadicZeroMod_q_div_nat (a := 1) hp (m + 1) (by omega)
          (by simpa only [pow_one] using hL)
      simpa only [u, mul_div_assoc, zero_add] using
        isPadicZeroMod_mul (isPadicZeroMod_of_int p c) h1
    have hHm : IsPadicZeroMod p 0 (genHarmonic 1 m) :=
      isPadicZeroMod_sum p 0 _ _ fun t ht => by
        rw [Finset.mem_Icc] at ht
        simpa only [pow_one, one_div, Int.cast_natCast] using
          isPadicZeroMod_inv_of_coprime p (t : ℤ) (by omega)
            (Nat.isCoprime_iff_coprime.mpr
              (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht.1 (by omega))))
    have hcpH : IsPadicZeroMod p 1 ((c : ℚ) * (p : ℚ) * genHarmonic 1 m) := by
      rw [mul_assoc]
      simpa only [zero_add, add_zero] using
        isPadicZeroMod_mul (isPadicZeroMod_of_int p c) (isPadicZeroMod_mul hp1 hHm)
    set P : ℚ := ∏ t ∈ Finset.Icc 1 m, (1 + (c : ℚ) * (p : ℚ) / (t : ℚ))
    rw [show (1 + u) * P - (1 + (c : ℚ) * (p : ℚ) * (genHarmonic 1 m + 1 / ((m + 1 : ℕ) : ℚ))) =
      (1 + u) * (P - (1 + (c : ℚ) * (p : ℚ) * genHarmonic 1 m)) +
        u * ((c : ℚ) * (p : ℚ) * genHarmonic 1 m) by simp only [u]; ring]
    refine isPadicZeroMod_add ?_ (isPadicZeroMod_mul hu1 hcpH)
    simpa only [zero_add] using isPadicZeroMod_mul
      (isPadicZeroMod_add (isPadicZeroMod_one p) (isPadicZeroMod_mono (by omega) hu1))
      (ih (by omega))

/-- Zhi-Wei Sun's full-block supercongruence (`p ≥ 5` prime, `n ≥ 1`):
`S(n * p - 1) - p * S(n - 1) ≡ 3 * n^4 * p^3 * H_{p - 1}^{(2)} * C(2*n, n)^3
≡ 2 * n^4 * p^4 * B_{p - 3} * C(2*n, n)^3 (mod p ^ 5)`. -/
theorem sun_full_block_supercongruence (p n : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    IsPadicZeroMod p 5
      (((sunCubicSum (n * p - 1) - (p : ℤ) * sunCubicSum (n - 1) : ℤ) : ℚ) -
        3 * (n : ℚ) ^ 4 * (p : ℚ) ^ 3 * genHarmonic 2 (p - 1) *
          (Nat.choose (2 * n) n : ℚ) ^ 3) ∧
    IsPadicZeroMod p 5
      (((sunCubicSum (n * p - 1) - (p : ℤ) * sunCubicSum (n - 1) : ℤ) : ℚ) -
        2 * (n : ℚ) ^ 4 * (p : ℚ) ^ 4 * bernoulli (p - 3) *
          (Nat.choose (2 * n) n : ℚ) ^ 3) := by
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  have hH2_1 : IsPadicZeroMod p 1 (genHarmonic 2 (p - 1)) := genHarmonic_two_mod_p hp hp5
  have hp2H2 : IsPadicZeroMod p 3 ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) :=
    isPadicZeroMod_mul (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1) hH2_1
  -- First evaluate `sunQuotient (n * p) - sunQuotient n` modulo `p ^ 4`.
  have hq_split : (sunQuotient (n * p) : ℚ) =
      ∑ j ∈ Finset.range n,
        ((Nat.choose ((n + j) * p - 1) (j * p) : ℚ) ^ 2 +
          ∑ i ∈ Finset.Icc 1 (p - 1), (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) := by
    unfold sunQuotient
    push_cast
    have hbij : (∑ k ∈ Finset.range (n * p), (Nat.choose (n * p - 1 + k) k : ℚ) ^ 2) =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range p,
          (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2 := by
      induction n with
      | zero => simp only [zero_mul, Finset.range_zero, Finset.sum_empty]
      | succ _ _ =>
        clear * - hp
        have hpos : 0 < p := hp.pos
        have hstep : ∀ (a m : ℕ), 1 ≤ a →
            (∑ k ∈ Finset.range (m * p), (Nat.choose (a * p - 1 + k) k : ℚ) ^ 2) =
            ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range p,
              (Nat.choose ((a + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2 := by
          intro a m ha
          induction m with
          | zero => simp only [zero_mul, Finset.range_zero, Finset.sum_empty]
          | succ t iht =>
            rw [show (t + 1) * p = t * p + p by ring, Finset.sum_range_add, iht,
              Finset.sum_range_succ]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have : a * p - 1 + (t * p + i) = (a + t) * p - 1 + i := by
              have : 1 ≤ a * p := Nat.mul_pos (by omega) hpos
              rw [add_mul]; omega
            rw [this]
        exact hstep _ _ (Nat.succ_pos _)
    rw [hbij]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ', add_zero, add_zero, add_comm]
    congr 1
    refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
    · intro r1 _ r2 _ h; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  -- For each `j < n`:
  -- (a) `i = 0` term: `C((n+j)*p - 1, j*p)^2 ≡ C(n-1+j, j)^2 * (1 - n*j*(n+j)*p^2*H2) (mod p^4)`
  -- (b) `1 ≤ i ≤ p - 1` sum: `≡ (3*n + 1) * (n + j)^2 * C(n-1+j, j)^2 * p^2 * H2 (mod p^4)`.
  have hj_mod : ∀ j ∈ Finset.range n,
      IsPadicZeroMod p 4
        (((Nat.choose ((n + j) * p - 1) (j * p) : ℚ) ^ 2 +
            ∑ i ∈ Finset.Icc 1 (p - 1),
              (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) -
          ((Nat.choose (n - 1 + j) j : ℚ) ^ 2 +
            ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
              (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ)) *
              (Nat.choose (n - 1 + j) j : ℚ) ^ 2 *
              ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)))) := by
    intro j _
    set c0 : ℚ := (Nat.choose (n - 1 + j) j : ℚ)
    set C0 : ℚ := (Nat.choose ((n + j) * p - 1) (j * p) : ℚ)
    set H : ℚ := (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)
    have hC0_mod := jacobsthal_choose_sub_one_mod_p4 hp hp5 n j hn
    set d : ℚ := (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) / 2
    have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
      isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
    have hd0 : IsPadicZeroMod p 0 d := by
      rw [show d = (2 : ℚ)⁻¹ * (((n : ℤ) * (j : ℤ) * ((n + j : ℕ) : ℤ) : ℤ) : ℚ) by
        simp only [d]; push_cast; ring]
      exact isPadicZeroMod_mul hinv2 (isPadicZeroMod_of_int p _)
    have hc0_0 : IsPadicZeroMod p 0 c0 := isPadicZeroMod_of_int p _
    have hC0_0 : IsPadicZeroMod p 0 C0 := isPadicZeroMod_of_int p _
    have hi0 : IsPadicZeroMod p 4 (C0 ^ 2 - (c0 ^ 2 - 2 * d * c0 ^ 2 * H)) := by
      have hd4 : IsPadicZeroMod p 4 (C0 - c0 * (1 - d * H)) := by
        simpa only [C0, c0, d, H, mul_assoc] using hC0_mod
      have hsum0 : IsPadicZeroMod p 0 (C0 + c0 * (1 - d * H)) :=
        isPadicZeroMod_add hC0_0 (isPadicZeroMod_mul hc0_0
          (isPadicZeroMod_sub (isPadicZeroMod_one p)
            (isPadicZeroMod_mul hd0 (isPadicZeroMod_mono (Nat.zero_le 3) hp2H2))))
      rw [show C0 ^ 2 - (c0 ^ 2 - 2 * d * c0 ^ 2 * H) =
        (C0 - c0 * (1 - d * H)) * (C0 + c0 * (1 - d * H)) + (c0 ^ 2 * d ^ 2) * (H * H) by ring]
      have t1 : IsPadicZeroMod p 4 ((C0 - c0 * (1 - d * H)) * (C0 + c0 * (1 - d * H))) := by
        simpa only [add_zero] using isPadicZeroMod_mul hd4 hsum0
      have t2 : IsPadicZeroMod p 4 ((c0 ^ 2 * d ^ 2) * (H * H)) :=
        isPadicZeroMod_mono (by omega : 4 ≤ 6) (by
          simpa only [zero_add, ← sq] using isPadicZeroMod_mul
            (isPadicZeroMod_mul (isPadicZeroMod_mul hc0_0 hc0_0) (isPadicZeroMod_mul hd0 hd0))
            (isPadicZeroMod_mul hp2H2 hp2H2))
      exact isPadicZeroMod_add t1 t2
    -- Ratio for `1 ≤ i ≤ p - 1`: `C((n+j)*p - 1 + i, j*p + i) = C0 * ((n+j)*p / i) * Pn / Pd`.
    have hi_ratio : ∀ i : ℕ, 1 ≤ i →
        (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) =
        C0 * (((n + j : ℕ) : ℚ) * (p : ℚ) / (i : ℚ)) *
          (∏ t ∈ Finset.Icc 1 (i - 1), (1 + ((n + j : ℕ) : ℚ) * (p : ℚ) / (t : ℚ))) /
          (∏ t ∈ Finset.Icc 1 i, (1 + (j : ℚ) * (p : ℚ) / (t : ℚ))) := by
      intro i hi1
      rcases i with _ | m
      · omega
      clear hi1
      induction m with
      | zero =>
        have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [Nat.add_sub_cancel, hemp, Finset.prod_empty, mul_one, Finset.Icc_self,
          Finset.prod_singleton, Nat.cast_one, div_one]
        have h := Nat.add_one_mul_choose_eq ((n + j) * p - 1) (j * p)
        have hpos : 1 ≤ (n + j) * p := Nat.mul_pos (by omega) hp.pos
        rw [show (n + j) * p - 1 + 1 = (n + j) * p by omega] at h
        have hq : ((n + j : ℕ) : ℚ) * (p : ℚ) * C0 =
            (Nat.choose ((n + j) * p) (j * p + 1) : ℚ) * ((j : ℚ) * (p : ℚ) + 1) := by
          have : (((n + j) * p : ℕ) : ℚ) * C0 =
              (Nat.choose ((n + j) * p) (j * p + 1) : ℚ) * ((j * p + 1 : ℕ) : ℚ) := by
            dsimp only [C0]; exact_mod_cast h
          push_cast at this ⊢; linarith
        have hd_nz : 1 + (j : ℚ) * (p : ℚ) ≠ 0 := by positivity
        rw [show (n + j) * p - 1 + 1 = (n + j) * p by omega, eq_div_iff hd_nz]
        linarith
      | succ s ihs =>
        rw [Nat.add_sub_cancel] at ihs ⊢
        have hu1 : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : s + 1 ∉ Finset.Icc 1 s := by simp only [Finset.mem_Icc]; omega
        have hu2 : Finset.Icc 1 (s + 2) = insert (s + 2) (Finset.Icc 1 (s + 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn2 : s + 2 ∉ Finset.Icc 1 (s + 1) := by simp only [Finset.mem_Icc]; omega
        have hstep := Nat.add_one_mul_choose_eq ((n + j) * p - 1 + (s + 1)) (j * p + (s + 1))
        have hpos : 1 ≤ (n + j) * p := Nat.mul_pos (by omega) hp.pos
        have hq : (((n + j : ℕ) : ℚ) * (p : ℚ) + ((s + 1 : ℕ) : ℚ)) *
            (Nat.choose ((n + j) * p - 1 + (s + 1)) (j * p + (s + 1)) : ℚ) =
            (Nat.choose ((n + j) * p - 1 + (s + 2)) (j * p + (s + 2)) : ℚ) *
              ((j : ℚ) * (p : ℚ) + ((s + 2 : ℕ) : ℚ)) := by
          rw [show (n + j) * p - 1 + (s + 1) + 1 = (n + j) * p - 1 + (s + 2) by omega,
            show j * p + (s + 1) + 1 = j * p + (s + 2) by omega] at hstep
          have h1 : (((n + j) * p - 1 + (s + 1) + 1 : ℕ) : ℚ) =
              ((n + j : ℕ) : ℚ) * (p : ℚ) + ((s + 1 : ℕ) : ℚ) := by
            rw [show (n + j) * p - 1 + (s + 1) + 1 = (n + j) * p + (s + 1) by omega]; push_cast; rfl
          rw [← h1]
          have : (((n + j) * p - 1 + (s + 1) + 1 : ℕ) : ℚ) *
              (Nat.choose ((n + j) * p - 1 + (s + 1)) (j * p + (s + 1)) : ℚ) =
              (Nat.choose ((n + j) * p - 1 + (s + 2)) (j * p + (s + 2)) : ℚ) *
                ((j * p + (s + 2) : ℕ) : ℚ) := by exact_mod_cast hstep
          push_cast at this ⊢; linarith
        have hd_pos : (0 : ℚ) < ∏ t ∈ Finset.Icc 1 (s + 1), (1 + (j : ℚ) * (p : ℚ) / (t : ℚ)) :=
          Finset.prod_pos fun t ht => by rw [Finset.mem_Icc] at ht; positivity
        have hdn := hd_pos.ne'
        have hs1 : ((s + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : s + 1 ≠ 0)
        have hs2 : ((s + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : s + 2 ≠ 0)
        have hjp : (j : ℚ) * (p : ℚ) + ((s + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hjp' : 1 + (j : ℚ) * (p : ℚ) / ((s + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [ihs] at hq
        rw [hu1, Finset.prod_insert hn1, hu2, Finset.prod_insert hn2]
        apply mul_right_cancel₀ hjp
        rw [← hq]
        field_simp; push_cast; ring
    have hi_term : ∀ i ∈ Finset.Icc 1 (p - 1),
        IsPadicZeroMod p 4
          ((Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2 -
            c0 ^ 2 * ((n + j : ℕ) : ℚ) ^ 2 *
              ((p : ℚ) ^ 2 / (i : ℚ) ^ 2 +
                2 * (n : ℚ) * (p : ℚ) ^ 3 * (genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
                2 * (j : ℚ) * (p : ℚ) ^ 3 * ((1 : ℚ) / (i : ℚ) ^ 3))) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [hi_ratio i hi.1]
      set Pn : ℚ := ∏ t ∈ Finset.Icc 1 (i - 1), (1 + ((n + j : ℕ) : ℚ) * (p : ℚ) / (t : ℚ))
      set Pd : ℚ := ∏ t ∈ Finset.Icc 1 i, (1 + (j : ℚ) * (p : ℚ) / (t : ℚ))
      have hPn : IsPadicZeroMod p 2
          (Pn - (1 + ((n + j : ℕ) : ℚ) * (p : ℚ) * genHarmonic 1 (i - 1))) := by
        simpa only [Pn, Int.cast_natCast] using
          prod_one_add_cp_mod_p2 hp ((n + j : ℕ) : ℤ) (i - 1) (by omega)
      have hPd : IsPadicZeroMod p 2 (Pd - (1 + (j : ℚ) * (p : ℚ) * genHarmonic 1 i)) := by
        simpa only [Pd, Int.cast_natCast] using
          prod_one_add_cp_mod_p2 hp (j : ℤ) i (by omega)
      have hH0 : ∀ L : ℕ, L < p → IsPadicZeroMod p 0 (genHarmonic 1 L) := fun L hL =>
        isPadicZeroMod_sum p 0 _ _ fun t ht => by
          rw [Finset.mem_Icc] at ht
          simpa only [pow_one, one_div, Int.cast_natCast] using
            isPadicZeroMod_inv_of_coprime p (t : ℤ) (by omega)
              (Nat.isCoprime_iff_coprime.mpr
                (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht.1 (by omega))))
      have hHi1_0 := hH0 (i - 1) (by omega)
      have hHi_0 := hH0 i (by omega)
      set a : ℚ := ((n + j : ℕ) : ℚ) * genHarmonic 1 (i - 1)
      set b : ℚ := (j : ℚ) * genHarmonic 1 i
      have ha0 : IsPadicZeroMod p 0 a :=
        isPadicZeroMod_mul (isPadicZeroMod_nat p (n + j)) hHi1_0
      have hb0 : IsPadicZeroMod p 0 b :=
        isPadicZeroMod_mul (isPadicZeroMod_nat p j) hHi_0
      have hPd_inv : IsPadicZeroMod p 0 Pd⁻¹ := by
        have h1 : IsPadicZeroMod p 1 (Pd - 1) := by
          have h1' := isPadicZeroMod_mono (by omega : 1 ≤ 2) hPd
          have h2' : IsPadicZeroMod p 1 ((p : ℚ) * b) := by
            simpa only [add_zero] using isPadicZeroMod_mul hp1 hb0
          simpa only [b, show Pd - (1 + (j : ℚ) * (p : ℚ) * genHarmonic 1 i) +
            (p : ℚ) * ((j : ℚ) * genHarmonic 1 i) = Pd - 1 by ring] using
            isPadicZeroMod_add h1' h2'
        rw [show Pd = 1 + (Pd - 1) by ring]
        exact isPadicZeroMod_inv_one_add p hp h1
      have hPd_nz : Pd ≠ 0 := (Finset.prod_pos fun t ht => by
        rw [Finset.mem_Icc] at ht; positivity).ne'
      have hC0_c0_2 : IsPadicZeroMod p 2 (C0 - c0) := by
        have h1 := isPadicZeroMod_mono (by omega : 2 ≤ 4) hC0_mod
        have h2 : IsPadicZeroMod p 2 (c0 * d * H) := isPadicZeroMod_mono (by omega : 2 ≤ 3)
          (by simpa only [zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_mul hc0_0 hd0) hp2H2)
        convert isPadicZeroMod_sub h1 h2 using 1
        ring
      have hPn0 : IsPadicZeroMod p 0 Pn := by
        have h1 : IsPadicZeroMod p 0 (1 + (p : ℚ) * a) := isPadicZeroMod_add
          (isPadicZeroMod_one p) (isPadicZeroMod_mono (by omega)
            (by simpa only [add_zero] using isPadicZeroMod_mul hp1 ha0))
        simpa only [a, show Pn - (1 + ((n + j : ℕ) : ℚ) * (p : ℚ) * genHarmonic 1 (i - 1)) +
          (1 + (p : ℚ) * (((n + j : ℕ) : ℚ) * genHarmonic 1 (i - 1))) = Pn by ring] using
          isPadicZeroMod_add (isPadicZeroMod_mono (by omega) hPn) h1
      -- `C0 * Pn / Pd ≡ c0 * (1 + p * (a - b)) (mod p ^ 2)`.
      have hlin2 : IsPadicZeroMod p 2 (C0 * Pn / Pd - c0 * (1 + (p : ℚ) * (a - b))) := by
        have hr : C0 * Pn / Pd - c0 * (1 + (p : ℚ) * (a - b)) =
            Pd⁻¹ * ((C0 - c0) * Pn +
              c0 * (Pn - (1 + (p : ℚ) * a)) -
              c0 * (1 + (p : ℚ) * (a - b)) * (Pd - (1 + (p : ℚ) * b)) -
              (c0 * b * (a - b)) * (p : ℚ) ^ 2) := by field_simp; ring
        rw [hr]
        have hab0 : IsPadicZeroMod p 0 (a - b) := isPadicZeroMod_sub ha0 hb0
        have h1ab : IsPadicZeroMod p 0 (1 + (p : ℚ) * (a - b)) :=
          isPadicZeroMod_add (isPadicZeroMod_one p)
            (isPadicZeroMod_mul (isPadicZeroMod_nat p p) hab0)
        have t1 : IsPadicZeroMod p 2 ((C0 - c0) * Pn) := by
          simpa only [add_zero] using isPadicZeroMod_mul hC0_c0_2 hPn0
        have t2 : IsPadicZeroMod p 2 (c0 * (Pn - (1 + (p : ℚ) * a))) := by
          simpa only [a, show (p : ℚ) * (((n + j : ℕ) : ℚ) * genHarmonic 1 (i - 1)) =
            ((n + j : ℕ) : ℚ) * (p : ℚ) * genHarmonic 1 (i - 1) by ring, zero_add] using
            isPadicZeroMod_mul hc0_0 hPn
        have t3 : IsPadicZeroMod p 2 (c0 * (1 + (p : ℚ) * (a - b)) * (Pd - (1 + (p : ℚ) * b))) := by
          simpa only [b, show (p : ℚ) * ((j : ℚ) * genHarmonic 1 i) =
            (j : ℚ) * (p : ℚ) * genHarmonic 1 i by ring, zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_mul hc0_0 h1ab) hPd
        have t4 : IsPadicZeroMod p 2 ((c0 * b * (a - b)) * (p : ℚ) ^ 2) := by
          simpa only [zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_mul (isPadicZeroMod_mul hc0_0 hb0) hab0)
              (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1)
        simpa only [zero_add] using isPadicZeroMod_mul hPd_inv
          (isPadicZeroMod_sub (isPadicZeroMod_sub (isPadicZeroMod_add t1 t2) t3) t4)
      -- Square: `(C0 * Pn / Pd)^2 ≡ c0^2 * (1 + 2 * p * (a - b)) (mod p ^ 2)`.
      have hsq2 : IsPadicZeroMod p 2
          ((C0 * Pn / Pd) ^ 2 - c0 ^ 2 * (1 + 2 * (p : ℚ) * (a - b))) := by
        set X : ℚ := C0 * Pn / Pd
        set Y : ℚ := c0 * (1 + (p : ℚ) * (a - b))
        have hab0 : IsPadicZeroMod p 0 (a - b) := isPadicZeroMod_sub ha0 hb0
        have hY0 : IsPadicZeroMod p 0 Y := isPadicZeroMod_mul hc0_0
          (isPadicZeroMod_add (isPadicZeroMod_one p)
            (isPadicZeroMod_mul (isPadicZeroMod_nat p p) hab0))
        have hX0 : IsPadicZeroMod p 0 X := by
          simpa only [X, div_eq_mul_inv] using
            isPadicZeroMod_mul (isPadicZeroMod_mul hC0_0 hPn0) hPd_inv
        rw [show X ^ 2 - c0 ^ 2 * (1 + 2 * (p : ℚ) * (a - b)) =
          (X - Y) * (X + Y) + (c0 ^ 2 * (a - b) ^ 2) * (p : ℚ) ^ 2 by simp only [Y]; ring]
        have t1 : IsPadicZeroMod p 2 ((X - Y) * (X + Y)) := by
          simpa only [add_zero] using isPadicZeroMod_mul hlin2 (isPadicZeroMod_add hX0 hY0)
        have t2 : IsPadicZeroMod p 2 ((c0 ^ 2 * (a - b) ^ 2) * (p : ℚ) ^ 2) := by
          simpa only [zero_add, ← sq] using isPadicZeroMod_mul
            (isPadicZeroMod_mul (isPadicZeroMod_mul hc0_0 hc0_0) (isPadicZeroMod_mul hab0 hab0))
            (isPadicZeroMod_mul hp1 hp1)
        exact isPadicZeroMod_add t1 t2
      -- Note `a - b = n * H_{i - 1} - j / i` and multiply by `((n + j) * p / i)^2`.
      have hab_eq : a - b = (n : ℚ) * genHarmonic 1 (i - 1) - (j : ℚ) / (i : ℚ) := by
        have hHi : genHarmonic 1 i = genHarmonic 1 (i - 1) + 1 / (i : ℚ) := by
          have hu : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : i ∉ Finset.Icc 1 (i - 1) := by simp only [Finset.mem_Icc]; omega
          simp only [genHarmonic, hu, Finset.sum_insert hnm, pow_one, add_comm]
        simp only [a, b, hHi]; push_cast; ring
      have hfactor2 : IsPadicZeroMod p 2 (((n + j : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 / (i : ℚ) ^ 2) := by
        have hi2 : IsPadicZeroMod p 0 (((i : ℚ) ^ 2)⁻¹) := by
          rw [← Int.cast_natCast, ← Int.cast_pow]
          exact isPadicZeroMod_inv_of_coprime p ((i : ℤ) ^ 2) (pow_ne_zero 2 (by omega))
            ((Nat.isCoprime_iff_coprime.mpr
              (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi.1 (by omega)))).pow_right)
        rw [div_eq_mul_inv, mul_comm _ (((i : ℚ) ^ 2)⁻¹), ← mul_assoc]
        have hnj2 : IsPadicZeroMod p 0 (((n + j : ℕ) : ℚ) ^ 2) := by
          simpa only [← sq, zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_nat p (n + j)) (isPadicZeroMod_nat p (n + j))
        simpa only [zero_add, ← sq] using
          isPadicZeroMod_mul (isPadicZeroMod_mul hi2 hnj2) (isPadicZeroMod_mul hp1 hp1)
      have hfinal := isPadicZeroMod_mul hfactor2 hsq2
      have hrew : ((n + j : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 2 / (i : ℚ) ^ 2 *
          ((C0 * Pn / Pd) ^ 2 - c0 ^ 2 * (1 + 2 * (p : ℚ) * (a - b))) =
          (C0 * (((n + j : ℕ) : ℚ) * (p : ℚ) / (i : ℚ)) * Pn / Pd) ^ 2 -
            c0 ^ 2 * ((n + j : ℕ) : ℚ) ^ 2 *
              ((p : ℚ) ^ 2 / (i : ℚ) ^ 2 +
                2 * (n : ℚ) * (p : ℚ) ^ 3 * (genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
                2 * (j : ℚ) * (p : ℚ) ^ 3 * ((1 : ℚ) / (i : ℚ) ^ 3)) := by
        rw [hab_eq]; ring
      rwa [hrew] at hfinal
    have hisum : IsPadicZeroMod p 4
        ((∑ i ∈ Finset.Icc 1 (p - 1),
          (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) -
          (3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 * c0 ^ 2 * H) := by
      have h1 := isPadicZeroMod_sum p 4 _ _ hi_term
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      have hsum_eval : (∑ i ∈ Finset.Icc 1 (p - 1),
          ((p : ℚ) ^ 2 / (i : ℚ) ^ 2 +
            2 * (n : ℚ) * (p : ℚ) ^ 3 * (genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
            2 * (j : ℚ) * (p : ℚ) ^ 3 * ((1 : ℚ) / (i : ℚ) ^ 3))) =
          H + 2 * (n : ℚ) * (p : ℚ) ^ 3 *
            (∑ i ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
          2 * (j : ℚ) * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, H,
          genHarmonic, div_eq_mul_inv, one_mul]
      rw [hsum_eval] at h1
      have hp3 : IsPadicZeroMod p 3 ((p : ℚ) ^ 3) := by
        simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hp1
      have hmhs : IsPadicZeroMod p 4
          (2 * (n : ℚ) * (p : ℚ) ^ 3 *
            ((∑ i ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
              3 / (2 * (p : ℚ)) * genHarmonic 2 (p - 1))) := by
        rw [mul_assoc]
        simpa only [zero_add] using isPadicZeroMod_mul
          (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using isPadicZeroMod_nat p (2 * n))
          (isPadicZeroMod_mul hp3 (sum_harmonic_div_sq_mod_p hp hp5))
      have hh3 : IsPadicZeroMod p 4 (2 * (j : ℚ) * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1)) := by
        rw [mul_assoc]
        simpa only [zero_add] using isPadicZeroMod_mul
          (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using isPadicZeroMod_nat p (2 * j))
          (isPadicZeroMod_mul hp3 (genHarmonic_three_mod_p hp hp5))
      have hcoef : IsPadicZeroMod p 0 (c0 ^ 2 * ((n + j : ℕ) : ℚ) ^ 2) :=
        (by
          have hnj2 : IsPadicZeroMod p 0 (((n + j : ℕ) : ℚ) ^ 2) := by
            simpa only [← sq, zero_add] using
            isPadicZeroMod_mul (isPadicZeroMod_nat p (n + j)) (isPadicZeroMod_nat p (n + j))
          simpa only [zero_add, ← sq] using
            isPadicZeroMod_mul (isPadicZeroMod_mul hc0_0 hc0_0) hnj2)
      have h2 : IsPadicZeroMod p 4 (c0 ^ 2 * ((n + j : ℕ) : ℚ) ^ 2 *
          (2 * (n : ℚ) * (p : ℚ) ^ 3 *
            ((∑ i ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
              3 / (2 * (p : ℚ)) * genHarmonic 2 (p - 1)) -
            2 * (j : ℚ) * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1))) := by
        simpa only [zero_add] using isPadicZeroMod_mul hcoef (isPadicZeroMod_sub hmhs hh3)
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hadd := isPadicZeroMod_add h1 h2
      have hsimp : ((∑ i ∈ Finset.Icc 1 (p - 1),
          (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) -
          c0 ^ 2 * ((n + j : ℕ) : ℚ) ^ 2 *
            (H + 2 * (n : ℚ) * (p : ℚ) ^ 3 *
              (∑ i ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
              2 * (j : ℚ) * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1))) +
          c0 ^ 2 * ((n + j : ℕ) : ℚ) ^ 2 *
            (2 * (n : ℚ) * (p : ℚ) ^ 3 *
              ((∑ i ∈ Finset.Icc 1 (p - 1), genHarmonic 1 (i - 1) / (i : ℚ) ^ 2) -
                3 / (2 * (p : ℚ)) * genHarmonic 2 (p - 1)) -
              2 * (j : ℚ) * (p : ℚ) ^ 3 * genHarmonic 3 (p - 1)) =
          (∑ i ∈ Finset.Icc 1 (p - 1),
            (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) -
            (3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 * c0 ^ 2 * H := by
        simp only [H]; field_simp; ring
      rwa [hsimp] at hadd
    have htot := isPadicZeroMod_add hi0 hisum
    simpa only [C0, c0, d, H, show (C0 ^ 2 - (c0 ^ 2 - 2 * d * c0 ^ 2 * H)) +
      ((∑ i ∈ Finset.Icc 1 (p - 1),
          (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) -
        (3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 * c0 ^ 2 * H) =
      (C0 ^ 2 + ∑ i ∈ Finset.Icc 1 (p - 1),
          (Nat.choose ((n + j) * p - 1 + i) (j * p + i) : ℚ) ^ 2) -
        (c0 ^ 2 + ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
            (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ)) * c0 ^ 2 * H) by
      simp only [d]; ring] using htot
  -- One-line WZ telescoping: `∑_{j < n} ((3*n + 1)*(n+j)^2 - n*j*(n+j) - n^3) * C(n-1+j, j)^2
  -- = (3 / 4) * n^3 * C(2*n, n)^2`.
  have hwz_quot : (∑ j ∈ Finset.range n,
      ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
        (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) - (n : ℚ) ^ 3) *
        (Nat.choose (n - 1 + j) j : ℚ) ^ 2) =
      (3 / 4 : ℚ) * (n : ℚ) ^ 3 * (Nat.choose (2 * n) n : ℚ) ^ 2 := by
    let K : ℕ → ℚ := fun j =>
      if j = 0 then 0
      else (n : ℚ) ^ 2 * (2 * (n : ℚ) + (j : ℚ)) * (Nat.choose (n - 1 + j) (j - 1) : ℚ) ^ 2
    have hstep : ∀ j ∈ Finset.range n,
        ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
          (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) - (n : ℚ) ^ 3) *
          (Nat.choose (n - 1 + j) j : ℚ) ^ 2 = K (j + 1) - K j := by
      intro j _
      have hKn : K (j + 1) =
          (2 * (n : ℚ) + (j : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 *
            (Nat.choose (n - 1 + j) j : ℚ) ^ 2 := by
        simp only [K, Nat.succ_ne_zero, ↓reduceIte, show n - 1 + (j + 1) = n + j by omega,
          Nat.add_sub_cancel]
        have hu : (n : ℚ) * (Nat.choose (n + j) j : ℚ) =
            ((n + j : ℕ) : ℚ) * (Nat.choose (n - 1 + j) j : ℚ) := by
          have := choose_upper_step_int n j hn; push_cast; exact_mod_cast this
        calc
          (n : ℚ) ^ 2 * (2 * (n : ℚ) + ((j + 1 : ℕ) : ℚ)) * (Nat.choose (n + j) j : ℚ) ^ 2
              = (2 * (n : ℚ) + ((j + 1 : ℕ) : ℚ)) * ((n : ℚ) * (Nat.choose (n + j) j : ℚ)) ^ 2 := by
                ring
          _ = (2 * (n : ℚ) + (j : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 *
                (Nat.choose (n - 1 + j) j : ℚ) ^ 2 := by rw [hu]; push_cast; ring
      have hKc : K j = (2 * (n : ℚ) + (j : ℚ)) * (j : ℚ) ^ 2 *
          (Nat.choose (n - 1 + j) j : ℚ) ^ 2 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp only [K, ↓reduceIte]; ring
        · simp only [K, if_neg (by omega : j ≠ 0)]
          have hl : (n : ℚ) * (Nat.choose (n - 1 + j) (j - 1) : ℚ) =
              (j : ℚ) * (Nat.choose (n - 1 + j) j : ℚ) := by
            exact_mod_cast choose_lower_step_int n j hn hj1
          calc
            (n : ℚ) ^ 2 * (2 * (n : ℚ) + (j : ℚ)) * (Nat.choose (n - 1 + j) (j - 1) : ℚ) ^ 2
                = (2 * (n : ℚ) + (j : ℚ)) * ((n : ℚ) * (Nat.choose (n - 1 + j) (j - 1) : ℚ)) ^ 2 :=
                  by ring
            _ = (2 * (n : ℚ) + (j : ℚ)) * (j : ℚ) ^ 2 * (Nat.choose (n - 1 + j) j : ℚ) ^ 2 := by
                rw [hl]; ring
      rw [hKn, hKc]; push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub K n]
    simp only [K, if_neg (by omega : n ≠ 0), ↓reduceIte, sub_zero,
      show n - 1 + n = 2 * n - 1 by omega]
    have hc : (Nat.choose (2 * n) n : ℚ) = 2 * (Nat.choose (2 * n - 1) (n - 1) : ℚ) := by
      exact_mod_cast choose_two_mul_eq_two_mul n hn
    rw [hc]; ring
  -- Deduce `b(n*p) ≡ b(n) + (n^3 * b(n) + (3/4)*n^3*C(2*n, n)^2) * p^2 * H_{p-1}^{(2)} (mod p^4)`.
  have hbn_mod : IsPadicZeroMod p 4
      ((sunQuotient (n * p) : ℚ) -
        ((sunQuotient n : ℚ) * (1 + (n : ℚ) ^ 3 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) +
          (3 / 4 : ℚ) * (n : ℚ) ^ 3 * (Nat.choose (2 * n) n : ℚ) ^ 2 *
            ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)))) := by
    have hs := isPadicZeroMod_sum p 4 _ _ hj_mod
    rw [Finset.sum_sub_distrib, ← hq_split] at hs
    have hrhs : (∑ j ∈ Finset.range n,
        ((Nat.choose (n - 1 + j) j : ℚ) ^ 2 +
          ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
            (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ)) *
            (Nat.choose (n - 1 + j) j : ℚ) ^ 2 *
            ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)))) =
        (sunQuotient n : ℚ) * (1 + (n : ℚ) ^ 3 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) +
          (3 / 4 : ℚ) * (n : ℚ) ^ 3 * (Nat.choose (2 * n) n : ℚ) ^ 2 *
            ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) := by
      have hqn : (sunQuotient n : ℚ) =
          ∑ j ∈ Finset.range n, (Nat.choose (n - 1 + j) j : ℚ) ^ 2 := by
        unfold sunQuotient; push_cast; rfl
      rw [Finset.sum_add_distrib, ← hqn, ← Finset.sum_mul, ← hwz_quot]
      have hsplit : (∑ j ∈ Finset.range n,
          ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
            (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ)) * (Nat.choose (n - 1 + j) j : ℚ) ^ 2) =
          (∑ j ∈ Finset.range n,
            ((3 * (n : ℚ) + 1) * ((n + j : ℕ) : ℚ) ^ 2 -
              (n : ℚ) * (j : ℚ) * ((n + j : ℕ) : ℚ) - (n : ℚ) ^ 3) *
              (Nat.choose (n - 1 + j) j : ℚ) ^ 2) +
          (n : ℚ) ^ 3 * (sunQuotient n : ℚ) := by
        rw [hqn, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]; ring
    rwa [hrhs] at hs
  -- Combine with `C(2*n*p, n*p) ≡ C(2*n, n) * (1 - n^3 * p^2 * H_{p-1}^{(2)}) (mod p^4)`.
  have hc2np : IsPadicZeroMod p 4
      ((Nat.choose (2 * n * p) (n * p) : ℚ) -
        (Nat.choose (2 * n) n : ℚ) *
          (1 - (n : ℚ) ^ 3 * (p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
    have h := jacobsthal_choose_mod_p4 hp hp5 (2 * n) n (by omega)
    rw [show 2 * n - n = n by omega] at h
    simpa only [show ((2 * n : ℕ) : ℚ) * (n : ℚ) * (n : ℚ) / 2 = (n : ℚ) ^ 3 by push_cast; ring]
      using h
  have hpart1 : IsPadicZeroMod p 5
      (((sunCubicSum (n * p - 1) - (p : ℤ) * sunCubicSum (n - 1) : ℤ) : ℚ) -
        3 * (n : ℚ) ^ 4 * (p : ℚ) ^ 3 * genHarmonic 2 (p - 1) *
          (Nat.choose (2 * n) n : ℚ) ^ 3) := by
    have hS1 : sunCubicSum (n * p - 1) =
        4 * ((n * p : ℕ) : ℤ) * (Nat.choose (2 * (n * p)) (n * p) : ℤ) *
          (sunQuotient (n * p) : ℤ) := by
      have hpos : 1 ≤ n * p := Nat.mul_pos (by omega) hp.pos
      rw [sunCubicSum_eq_range, show n * p - 1 + 1 = n * p by omega, andersen_factorization]
    have hS2 : sunCubicSum (n - 1) =
        4 * (n : ℤ) * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) := by
      rw [sunCubicSum_eq_range, show n - 1 + 1 = n by omega, andersen_factorization]
    rw [hS1, hS2, show 2 * (n * p) = 2 * n * p by ring]
    set Cnp : ℚ := (Nat.choose (2 * n * p) (n * p) : ℚ)
    set Cn : ℚ := (Nat.choose (2 * n) n : ℚ)
    set bnp : ℚ := (sunQuotient (n * p) : ℚ)
    set bn : ℚ := (sunQuotient n : ℚ)
    set H : ℚ := (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)
    have hprod4 : IsPadicZeroMod p 4
        (4 * (n : ℚ) * (Cnp * bnp - Cn * bn) - 3 * (n : ℚ) ^ 4 * Cn ^ 3 * H) := by
      set B_rhs : ℚ := bn * (1 + (n : ℚ) ^ 3 * H) + (3 / 4 : ℚ) * (n : ℚ) ^ 3 * Cn ^ 2 * H
      set C_rhs : ℚ := Cn * (1 - (n : ℚ) ^ 3 * H)
      have hr : 4 * (n : ℚ) * (Cnp * bnp - Cn * bn) - 3 * (n : ℚ) ^ 4 * Cn ^ 3 * H =
          4 * (n : ℚ) * Cnp * (bnp - B_rhs) +
          (Cnp - C_rhs) * (4 * (n : ℚ) * B_rhs) -
          (4 * (n : ℚ) ^ 7 * Cn * bn + 3 * (n : ℚ) ^ 7 * Cn ^ 3) * (H * H) := by
        simp only [B_rhs, C_rhs]; ring
      rw [hr]
      have h4B0 : IsPadicZeroMod p 0 (4 * (n : ℚ) * B_rhs) := by
        rw [show 4 * (n : ℚ) * B_rhs = 4 * (n : ℚ) * bn +
          (4 * (n : ℚ) ^ 4 * bn + 3 * (n : ℚ) ^ 4 * Cn ^ 2) * H by simp only [B_rhs]; ring]
        have hi1 : IsPadicZeroMod p 0 (4 * (n : ℚ) * bn) := by
          simpa only [bn, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
            isPadicZeroMod_of_int p (4 * (n : ℤ) * (sunQuotient n : ℤ))
        have hi2 : IsPadicZeroMod p 0 (4 * (n : ℚ) ^ 4 * bn + 3 * (n : ℚ) ^ 4 * Cn ^ 2) := by
          rw [show (4 * (n : ℚ) ^ 4 * bn + 3 * (n : ℚ) ^ 4 * Cn ^ 2 : ℚ) =
            ((4 * (n : ℤ) ^ 4 * (sunQuotient n : ℤ) +
              3 * (n : ℤ) ^ 4 * (Nat.choose (2 * n) n : ℤ) ^ 2 : ℤ) : ℚ) by
            simp only [bn, Cn]; push_cast; ring]
          exact isPadicZeroMod_of_int p _
        exact isPadicZeroMod_add hi1
          (isPadicZeroMod_mul hi2 (isPadicZeroMod_mono (Nat.zero_le 3) hp2H2))
      have t1 : IsPadicZeroMod p 4 (4 * (n : ℚ) * Cnp * (bnp - B_rhs)) := by
        have hc : IsPadicZeroMod p 0 (4 * (n : ℚ) * Cnp) :=
          (by simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
            isPadicZeroMod_of_int p (4 * (n : ℤ) * (Nat.choose (2 * n * p) (n * p) : ℤ)))
        have hb : IsPadicZeroMod p 4 (bnp - B_rhs) := by
          simpa only [bnp, B_rhs, bn, Cn, H, mul_assoc] using hbn_mod
        simpa only [zero_add] using isPadicZeroMod_mul hc hb
      have t2 : IsPadicZeroMod p 4 ((Cnp - C_rhs) * (4 * (n : ℚ) * B_rhs)) := by
        have hc : IsPadicZeroMod p 4 (Cnp - C_rhs) := by
          simpa only [Cnp, C_rhs, Cn, H, mul_assoc] using hc2np
        simpa only [add_zero] using isPadicZeroMod_mul hc h4B0
      have t3 : IsPadicZeroMod p 4
          ((4 * (n : ℚ) ^ 7 * Cn * bn + 3 * (n : ℚ) ^ 7 * Cn ^ 3) * (H * H)) := by
        have hc : IsPadicZeroMod p 0 (4 * (n : ℚ) ^ 7 * Cn * bn + 3 * (n : ℚ) ^ 7 * Cn ^ 3) := by
          rw [show (4 * (n : ℚ) ^ 7 * Cn * bn + 3 * (n : ℚ) ^ 7 * Cn ^ 3 : ℚ) =
            ((4 * (n : ℤ) ^ 7 * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) +
              3 * (n : ℤ) ^ 7 * (Nat.choose (2 * n) n : ℤ) ^ 3 : ℤ) : ℚ) by
            simp only [Cn, bn]; push_cast; ring]
          exact isPadicZeroMod_of_int p _
        exact isPadicZeroMod_mono (by omega : 4 ≤ 6)
          (by simpa only [zero_add] using isPadicZeroMod_mul hc (isPadicZeroMod_mul hp2H2 hp2H2))
      exact isPadicZeroMod_sub (isPadicZeroMod_add t1 t2) t3
    have hmul := isPadicZeroMod_mul hp1 hprod4
    have hrew : (p : ℚ) * (4 * (n : ℚ) * (Cnp * bnp - Cn * bn) - 3 * (n : ℚ) ^ 4 * Cn ^ 3 * H) =
        (((4 * ((n * p : ℕ) : ℤ) * (Nat.choose (2 * n * p) (n * p) : ℤ) *
            (sunQuotient (n * p) : ℤ) -
          (p : ℤ) * (4 * (n : ℤ) * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ)) : ℤ) : ℚ) -
          3 * (n : ℚ) ^ 4 * (p : ℚ) ^ 3 * genHarmonic 2 (p - 1) * Cn ^ 3) := by
      simp only [Cnp, Cn, bnp, bn, H]; push_cast; ring
    rwa [show 1 + 4 = 5 from rfl, hrew] at hmul
  refine ⟨hpart1, ?_⟩
  have hbern := genHarmonic_two_mod_p_sq_bernoulli hp hp5
  have hshift : IsPadicZeroMod p 5
      (3 * (n : ℚ) ^ 4 * (Nat.choose (2 * n) n : ℚ) ^ 3 *
        ((p : ℚ) ^ 3 * (genHarmonic 2 (p - 1) - 2 / 3 * (p : ℚ) * bernoulli (p - 3)))) := by
    have hc : IsPadicZeroMod p 0 (3 * (n : ℚ) ^ 4 * (Nat.choose (2 * n) n : ℚ) ^ 3) := by
      rw [show (3 * (n : ℚ) ^ 4 * (Nat.choose (2 * n) n : ℚ) ^ 3 : ℚ) =
        ((3 * (n : ℤ) ^ 4 * (Nat.choose (2 * n) n : ℤ) ^ 3 : ℤ) : ℚ) by push_cast; ring]
      exact isPadicZeroMod_of_int p _
    have hp3 : IsPadicZeroMod p 3 ((p : ℚ) ^ 3) := by
      simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hp1
    simpa only [zero_add] using isPadicZeroMod_mul hc (isPadicZeroMod_mul hp3 hbern)
  have hadd := isPadicZeroMod_add hpart1 hshift
  convert hadd using 1
  ring

/-- Tail expansion `∑_{r = 1}^{(p - 1) / 3} (21*(n*p - r) + 8) * C(2*(n*p - r), n*p - r)^3`
modulo `p ^ 5` for every prime `p ≡ 1 (mod 3)` and every `n ≥ 1`. -/
private lemma sun_tail_third_mod_p5 {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) (n : ℕ)
    (hn : 1 ≤ n) :
    IsPadicZeroMod p 5
      (((sunCubicSum (n * p - 1) - sunCubicSum ((n - 1) * p + (2 * p - 2) / 3) : ℤ) : ℚ) -
        ((n : ℚ) ^ 3 * (p : ℚ) ^ 3 * (Nat.choose (2 * n) n : ℚ) ^ 3 * zeilbergerThirdSum p +
          6 * (n : ℚ) ^ 4 * (p : ℚ) ^ 4 * (Nat.choose (2 * n) n : ℚ) ^ 3 *
            auHarmonicThirdSum p)) := by
  have hp7 : 7 ≤ p := prime_ge_seven_of_mod3_eq1 hp hmod
  set M : ℕ := (p - 1) / 3
  have hpM : p = 3 * M + 1 := by omega
  have h2p : (2 * p - 2) / 3 = 2 * M := by omega
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  -- Rewrite the tail difference as `∑_{r = 1}^M (21*(n*p - r) + 8) * C(2*(n*p - r), n*p - r)^3`.
  have htail_eq : ((sunCubicSum (n * p - 1) - sunCubicSum ((n - 1) * p + 2 * M) : ℤ) : ℚ) =
      ∑ r ∈ Finset.Icc 1 M,
        (21 * (((n * p - r : ℕ) : ℚ)) + 8) *
          (Nat.choose (2 * (n * p - r)) (n * p - r) : ℚ) ^ 3 := by
    have hle : (n - 1) * p + 2 * M + 1 ≤ n * p := by
      have : n * p = (n - 1) * p + p := by
        simpa only [add_mul, one_mul] using congrArg (· * p) (show n = n - 1 + 1 by omega)
      omega
    have hdiff : sunCubicSum (n * p - 1) - sunCubicSum ((n - 1) * p + 2 * M) =
        ∑ k ∈ Finset.Icc ((n - 1) * p + 2 * M + 1) (n * p - 1),
          (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3 := by
      unfold sunCubicSum
      have hu : Finset.Icc 0 (n * p - 1) =
          Finset.Icc 0 ((n - 1) * p + 2 * M) ∪
            Finset.Icc ((n - 1) * p + 2 * M + 1) (n * p - 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 0 ((n - 1) * p + 2 * M))
          (Finset.Icc ((n - 1) * p + 2 * M + 1) (n * p - 1)) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega
      rw [hu, Finset.sum_union hd, add_sub_cancel_left]
    rw [hdiff]
    push_cast
    have hnp_eq : n * p = (n - 1) * p + 3 * M + 1 := by
      have : n * p = (n - 1) * p + p := by
        simpa only [add_mul, one_mul] using congrArg (· * p) (show n = n - 1 + 1 by omega)
      omega
    refine Finset.sum_bij (fun k _ => n * p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨n * p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [show n * p - (n * p - k) = k by omega]
  -- Exact backward central-binomial identity for `1 ≤ r ≤ N`:
  have hcb_back : ∀ (N r : ℕ), 1 ≤ r → r ≤ N →
      (Nat.choose (2 * (N - r)) (N - r) : ℚ) =
        -(N : ℚ) / ((r : ℚ) * (Nat.choose (2 * r) r : ℚ)) * (Nat.choose (2 * N) N : ℚ) *
          (∏ j ∈ Finset.Icc 1 (r - 1), (1 - (N : ℚ) / (j : ℚ))) ^ 2 /
          (∏ j ∈ Finset.Icc 1 (2 * r - 1), (1 - 2 * (N : ℚ) / (j : ℚ))) := by
    intro N r hr1 hrN
    rcases r with _ | m
    · omega
    clear hr1
    induction m with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [zero_add, tsub_self, hemp, Finset.prod_empty, one_pow, mul_one,
        show 2 * 1 - 1 = 1 from rfl, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one,
        div_one, show Nat.choose 2 1 = 2 from rfl, Nat.cast_ofNat]
      have hcs := choose_central_step (N - 1)
      rw [show N - 1 + 1 = N by omega] at hcs
      have hcsq : (N : ℚ) * (Nat.choose (2 * N) N : ℚ) =
          2 * (2 * (N : ℚ) - 1) * (Nat.choose (2 * (N - 1)) (N - 1) : ℚ) := by
        have : (((N - 1 : ℕ) : ℚ) + 1) * (Nat.choose (2 * N) N : ℚ) =
            2 * (2 * ((N - 1 : ℕ) : ℚ) + 1) * (Nat.choose (2 * (N - 1)) (N - 1) : ℚ) := by
          exact_mod_cast hcs
        rw [Nat.cast_sub hrN, Nat.cast_one] at this; linarith
      have hd : 1 - 2 * (N : ℚ) ≠ 0 := by
        have : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hrN
        linarith
      rw [eq_div_iff hd]
      linear_combination (1 / 2 : ℚ) * hcsq
    | succ s ihs =>
      have ih1 := ihs (by omega)
      rw [Nat.add_sub_cancel] at ih1 ⊢
      have hcs := choose_central_step (N - (s + 2))
      rw [show N - (s + 2) + 1 = N - (s + 1) by omega] at hcs
      have hcsq : ((N : ℚ) - ((s + 1 : ℕ) : ℚ)) *
          (Nat.choose (2 * (N - (s + 1))) (N - (s + 1)) : ℚ) =
          2 * (2 * (N : ℚ) - ((2 * s + 3 : ℕ) : ℚ)) *
            (Nat.choose (2 * (N - (s + 2))) (N - (s + 2)) : ℚ) := by
        have : (((N - (s + 2) : ℕ) : ℚ) + 1) *
            (Nat.choose (2 * (N - (s + 1))) (N - (s + 1)) : ℚ) =
            2 * (2 * ((N - (s + 2) : ℕ) : ℚ) + 1) *
              (Nat.choose (2 * (N - (s + 2))) (N - (s + 2)) : ℚ) := by exact_mod_cast hcs
        rw [Nat.cast_sub (by omega : s + 2 ≤ N)] at this; push_cast at this ⊢; linarith
      have hcr : ((s + 2 : ℕ) : ℚ) * (Nat.choose (2 * (s + 2)) (s + 2) : ℚ) =
          2 * ((2 * s + 3 : ℕ) : ℚ) * (Nat.choose (2 * (s + 1)) (s + 1) : ℚ) := by
        have := choose_central_step (s + 1)
        have hq : (((s + 1 : ℕ) : ℚ) + 1) * (Nat.choose (2 * (s + 2)) (s + 2) : ℚ) =
            2 * (2 * ((s + 1 : ℕ) : ℚ) + 1) * (Nat.choose (2 * (s + 1)) (s + 1) : ℚ) := by
          exact_mod_cast this
        push_cast at hq ⊢; linarith
      have hu1 : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1 : s + 1 ∉ Finset.Icc 1 s := by simp only [Finset.mem_Icc]; omega
      have hu2 : Finset.Icc 1 (2 * (s + 2) - 1) =
          insert (2 * s + 3) (insert (2 * s + 2) (Finset.Icc 1 (2 * (s + 1) - 1))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn2a : 2 * s + 3 ∉ insert (2 * s + 2) (Finset.Icc 1 (2 * (s + 1) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn2b : 2 * s + 2 ∉ Finset.Icc 1 (2 * (s + 1) - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [ih1] at hcsq
      rw [hu1, Finset.prod_insert hn1, hu2, Finset.prod_insert hn2a, Finset.prod_insert hn2b]
      have hd_nz : (∏ j ∈ Finset.Icc 1 (2 * (s + 1) - 1), (1 - 2 * (N : ℚ) / (j : ℚ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => by
          rw [Finset.mem_Icc] at hj
          have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
          have : (j : ℚ) < 2 * (N : ℚ) := by exact_mod_cast (by omega : j < 2 * N)
          intro h0; have : (j : ℚ) = 2 * (N : ℚ) := by field_simp at h0; linarith
          linarith
      have hNge : (s : ℚ) + 2 ≤ (N : ℚ) := by exact_mod_cast hrN
      have hf1 : 2 * (N : ℚ) - ((2 * s + 3 : ℕ) : ℚ) ≠ 0 := by push_cast; linarith
      have hf2 : 1 - 2 * (N : ℚ) / ((2 * s + 3 : ℕ) : ℚ) ≠ 0 := by
        have hd : ((2 * s + 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * s + 3 ≠ 0)
        intro h0; field_simp at h0; push_cast at h0; linarith
      have hf3 : 1 - 2 * (N : ℚ) / ((2 * s + 2 : ℕ) : ℚ) ≠ 0 := by
        have hd : ((2 * s + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * s + 2 ≠ 0)
        intro h0; field_simp at h0; push_cast at h0; linarith
      have hs1_nz : ((s + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : s + 1 ≠ 0)
      have hs2_nz : ((s + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : s + 2 ≠ 0)
      have hs23_nz : ((2 * s + 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * s + 3 ≠ 0)
      have hs22_nz : ((2 * s + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * s + 2 ≠ 0)
      have hc1_nz : (Nat.choose (2 * (s + 1)) (s + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2_nz : (Nat.choose (2 * (s + 2)) (s + 2) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      apply mul_left_cancel₀ (show 2 * (2 * (N : ℚ) - ((2 * s + 3 : ℕ) : ℚ)) ≠ 0 by positivity)
      rw [← hcsq]
      have h1 : 1 - 2 * (N : ℚ) / ((2 * s + 2 : ℕ) : ℚ) =
          1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ) := by push_cast; field_simp
      have hs1N : 1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ) ≠ 0 := by rwa [← h1]
      rw [h1]
      have hq1 : 2 * (2 * (N : ℚ) - ((2 * s + 3 : ℕ) : ℚ)) /
          (1 - 2 * (N : ℚ) / ((2 * s + 3 : ℕ) : ℚ)) = -2 * ((2 * s + 3 : ℕ) : ℚ) := by
        rw [div_eq_iff hf2]; field_simp; ring
      have hq2 : (1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)) ^ 2 /
          (1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)) =
          -((N : ℚ) - ((s + 1 : ℕ) : ℚ)) / ((s + 1 : ℕ) : ℚ) := by
        rw [sq, mul_div_cancel_left₀ _ hs1N]; field_simp; ring
      have hq3 : (2 * ((2 * s + 3 : ℕ) : ℚ)) /
          (((s + 2 : ℕ) : ℚ) * (Nat.choose (2 * (s + 2)) (s + 2) : ℚ)) =
          ((Nat.choose (2 * (s + 1)) (s + 1) : ℚ))⁻¹ := by
        rw [div_eq_iff (mul_ne_zero hs2_nz hc2_nz), eq_comm, inv_mul_eq_iff_eq_mul₀ hc1_nz]
        linear_combination hcr
      set P1 : ℚ := (∏ x ∈ Finset.Icc 1 s, (1 - (N : ℚ) / (x : ℚ))) ^ 2
      set P2 : ℚ := ∏ x ∈ Finset.Icc 1 (2 * (s + 1) - 1), (1 - 2 * (N : ℚ) / (x : ℚ))
      calc
        ((N : ℚ) - ((s + 1 : ℕ) : ℚ)) *
            (-(N : ℚ) / (((s + 1 : ℕ) : ℚ) * (Nat.choose (2 * (s + 1)) (s + 1) : ℚ)) *
              (Nat.choose (2 * N) N : ℚ) * P1 / P2)
            = -(N : ℚ) * (Nat.choose (2 * N) N : ℚ) * P1 / P2 *
                (((N : ℚ) - ((s + 1 : ℕ) : ℚ)) / ((s + 1 : ℕ) : ℚ)) *
                ((Nat.choose (2 * (s + 1)) (s + 1) : ℚ))⁻¹ := by ring
        _ = -(N : ℚ) * (Nat.choose (2 * N) N : ℚ) * P1 / P2 *
                (-((1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)) ^ 2 /
                  (1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)))) *
                ((2 * ((2 * s + 3 : ℕ) : ℚ)) /
                  (((s + 2 : ℕ) : ℚ) * (Nat.choose (2 * (s + 2)) (s + 2) : ℚ))) := by
              rw [hq2, hq3]; ring
        _ = -(N : ℚ) * (Nat.choose (2 * N) N : ℚ) * P1 / P2 *
                ((1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)) ^ 2 /
                  (1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ))) *
                ((2 * (2 * (N : ℚ) - ((2 * s + 3 : ℕ) : ℚ)) /
                  (1 - 2 * (N : ℚ) / ((2 * s + 3 : ℕ) : ℚ))) /
                  (((s + 2 : ℕ) : ℚ) * (Nat.choose (2 * (s + 2)) (s + 2) : ℚ))) := by
              rw [hq1]; ring
        _ = 2 * (2 * (N : ℚ) - ((2 * s + 3 : ℕ) : ℚ)) *
              (-(N : ℚ) / (((s + 2 : ℕ) : ℚ) * (Nat.choose (2 * (s + 2)) (s + 2) : ℚ)) *
                (Nat.choose (2 * N) N : ℚ) *
                ((1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)) *
                  ∏ x ∈ Finset.Icc 1 s, (1 - (N : ℚ) / (x : ℚ))) ^ 2 /
                ((1 - 2 * (N : ℚ) / ((2 * s + 3 : ℕ) : ℚ)) *
                  ((1 - (N : ℚ) / ((s + 1 : ℕ) : ℚ)) * P2))) := by
              simp only [P1, div_eq_mul_inv, mul_inv]; ring
  -- Expand each summand `1 ≤ r ≤ M` modulo `p ^ 5`.
  rw [h2p, htail_eq]
  have hrhs_sum : (n : ℚ) ^ 3 * (p : ℚ) ^ 3 * (Nat.choose (2 * n) n : ℚ) ^ 3 *
        zeilbergerThirdSum p +
      6 * (n : ℚ) ^ 4 * (p : ℚ) ^ 4 * (Nat.choose (2 * n) n : ℚ) ^ 3 * auHarmonicThirdSum p =
      ∑ r ∈ Finset.Icc 1 M,
        (n : ℚ) ^ 3 * (p : ℚ) ^ 3 * (Nat.choose (2 * n) n : ℚ) ^ 3 *
          (((21 * (r : ℚ) - 8) + 6 * (n : ℚ) * (p : ℚ) *
            ((21 * (r : ℚ) - 8) * (genHarmonic 1 (2 * r - 1) - genHarmonic 1 (r - 1)) - 7 / 2)) /
            ((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)) := by
    unfold zeilbergerThirdSum auHarmonicThirdSum
    rw [show (p - 1) / 3 = M from rfl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hrhs_sum, ← Finset.sum_sub_distrib]
  refine isPadicZeroMod_sum p 5 _ _ fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hrN : r ≤ n * p := by have : p ≤ n * p := Nat.le_mul_of_pos_left p (by omega); omega
  have h2r_lt : 2 * r < p := by omega
  have hcb_mod2 : IsPadicZeroMod p 2
      ((Nat.choose (2 * (n * p)) (n * p) : ℚ) - (Nat.choose (2 * n) n : ℚ)) := by
    have h1 := isPadicZeroMod_mono (by omega : 2 ≤ 4)
      (jacobsthal_choose_mod_p4 hp (by omega) (2 * n) n (by omega))
    have h2 : IsPadicZeroMod p 2
        ((Nat.choose (2 * n) n : ℚ) * (((2 * n : ℕ) : ℚ) * (n : ℚ) * ((2 * n - n : ℕ) : ℚ) / 2) *
          ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1))) := by
      have hc : IsPadicZeroMod p 0
          ((Nat.choose (2 * n) n : ℚ) * (((2 * n : ℕ) : ℚ) * (n : ℚ) * ((n : ℕ) : ℚ) / 2)) := by
        rw [show (Nat.choose (2 * n) n : ℚ) * (((2 * n : ℕ) : ℚ) * (n : ℚ) * (n : ℚ) / 2) =
          (((Nat.choose (2 * n) n : ℤ) * (n : ℤ) ^ 3 : ℤ) : ℚ) by push_cast; ring]
        exact isPadicZeroMod_of_int p _
      rw [show 2 * n - n = n by omega]
      exact isPadicZeroMod_mono (by omega : 2 ≤ 3) (by
        simpa only [zero_add] using isPadicZeroMod_mul hc
          (isPadicZeroMod_mul (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1)
            (genHarmonic_two_mod_p hp (by omega))))
    rw [show 2 * (n * p) = 2 * n * p by ring]
    simpa only [show (Nat.choose (2 * n * p) (n * p) : ℚ) -
        (Nat.choose (2 * n) n : ℚ) *
          (1 - ((2 * n : ℕ) : ℚ) * (n : ℚ) * ((2 * n - n : ℕ) : ℚ) / 2 *
            (p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) -
        (Nat.choose (2 * n) n : ℚ) * (((2 * n : ℕ) : ℚ) * (n : ℚ) * ((2 * n - n : ℕ) : ℚ) / 2) *
          ((p : ℚ) ^ 2 * genHarmonic 2 (p - 1)) =
      (Nat.choose (2 * n * p) (n * p) : ℚ) - (Nat.choose (2 * n) n : ℚ) by ring] using
      isPadicZeroMod_sub h1 h2
  -- Show `Q_r := C(2*N, N) * Pn^2 / Pd ≡ C(2*n, n) * (1 + 2*n*p*(H_{2r-1} - H_{r-1})) (mod p^2)`.
  set Pn : ℚ := ∏ j ∈ Finset.Icc 1 (r - 1), (1 - ((n * p : ℕ) : ℚ) / (j : ℚ))
  set Pd : ℚ := ∏ j ∈ Finset.Icc 1 (2 * r - 1), (1 - 2 * ((n * p : ℕ) : ℚ) / (j : ℚ))
  set Hr1 : ℚ := genHarmonic 1 (r - 1)
  set H2r : ℚ := genHarmonic 1 (2 * r - 1)
  have hH0 : ∀ L : ℕ, L < p → IsPadicZeroMod p 0 (genHarmonic 1 L) := fun L hL =>
    isPadicZeroMod_sum p 0 _ _ fun j hj => by
      rw [Finset.mem_Icc] at hj
      simpa only [pow_one, one_div, Int.cast_natCast] using
        isPadicZeroMod_inv_of_coprime p (j : ℤ) (by omega)
          (Nat.isCoprime_iff_coprime.mpr
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj.1 (by omega))))
  have hHr1_0 : IsPadicZeroMod p 0 Hr1 := hH0 (r - 1) (by omega)
  have hH2r_0 : IsPadicZeroMod p 0 H2r := hH0 (2 * r - 1) (by omega)
  have hPn2 : IsPadicZeroMod p 2 (Pn - (1 - (n : ℚ) * (p : ℚ) * Hr1)) := by
    have h := prod_one_add_cp_mod_p2 hp (-(n : ℤ)) (r - 1) (by omega)
    have hpe : (∏ t ∈ Finset.Icc 1 (r - 1), (1 + ((-(n : ℤ) : ℤ) : ℚ) * (p : ℚ) / (t : ℚ))) = Pn :=
      Finset.prod_congr rfl fun _ _ => by push_cast; ring
    rw [hpe] at h
    simpa only [Hr1, show 1 + ((-(n : ℤ) : ℤ) : ℚ) * (p : ℚ) * Hr1 =
      1 - (n : ℚ) * (p : ℚ) * Hr1 by push_cast; ring] using h
  have hPd2 : IsPadicZeroMod p 2 (Pd - (1 - 2 * (n : ℚ) * (p : ℚ) * H2r)) := by
    have h := prod_one_add_cp_mod_p2 hp (-2 * (n : ℤ)) (2 * r - 1) (by omega)
    have hpe : (∏ t ∈ Finset.Icc 1 (2 * r - 1),
        (1 + ((-2 * (n : ℤ) : ℤ) : ℚ) * (p : ℚ) / (t : ℚ))) = Pd :=
      Finset.prod_congr rfl fun _ _ => by push_cast; ring
    rw [hpe] at h
    simpa only [H2r, show 1 + ((-2 * (n : ℤ) : ℤ) : ℚ) * (p : ℚ) * H2r =
      1 - 2 * (n : ℚ) * (p : ℚ) * H2r by push_cast; ring] using h
  have hPn0 : IsPadicZeroMod p 0 Pn := by
    have h1 : IsPadicZeroMod p 0 (1 - (n : ℚ) * (p : ℚ) * Hr1) :=
      isPadicZeroMod_sub (isPadicZeroMod_one p)
        (isPadicZeroMod_mul (isPadicZeroMod_of_int p ((n : ℤ) * (p : ℤ)) |> fun h => by
          simpa only [Int.cast_mul, Int.cast_natCast] using h) hHr1_0)
    simpa only [sub_add_cancel] using isPadicZeroMod_add (isPadicZeroMod_mono (by omega) hPn2) h1
  have hPd_inv : IsPadicZeroMod p 0 Pd⁻¹ := by
    have h1 : IsPadicZeroMod p 1 (Pd - 1) := by
      have ha := isPadicZeroMod_mono (by omega : 1 ≤ 2) hPd2
      have hb : IsPadicZeroMod p 1 (2 * (n : ℚ) * (p : ℚ) * H2r) := by
        rw [show 2 * (n : ℚ) * (p : ℚ) * H2r = (p : ℚ) * (2 * (n : ℚ) * H2r) by ring]
        simpa only [add_zero] using isPadicZeroMod_mul hp1
          (isPadicZeroMod_mul
            (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using isPadicZeroMod_nat p (2 * n))
            hH2r_0)
      simpa only [show Pd - (1 - 2 * (n : ℚ) * (p : ℚ) * H2r) - 2 * (n : ℚ) * (p : ℚ) * H2r =
        Pd - 1 by ring] using isPadicZeroMod_sub ha hb
    rw [show Pd = 1 + (Pd - 1) by ring]
    exact isPadicZeroMod_inv_one_add p hp h1
  have hPd_nz : Pd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => by
    rw [Finset.mem_Icc] at hj
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have : (j : ℚ) < 2 * ((n * p : ℕ) : ℚ) := by exact_mod_cast (by omega : j < 2 * (n * p))
    intro h0; have : (j : ℚ) = 2 * ((n * p : ℕ) : ℚ) := by field_simp at h0; linarith
    linarith
  set Cnp : ℚ := (Nat.choose (2 * (n * p)) (n * p) : ℚ)
  set Cn : ℚ := (Nat.choose (2 * n) n : ℚ)
  set δ : ℚ := H2r - Hr1
  have hδ0 : IsPadicZeroMod p 0 δ := isPadicZeroMod_sub hH2r_0 hHr1_0
  -- Small subring `R0 = ℤ_{(p)}` to avoid boilerplate on products of `p`-integral terms.
  let R0 : Subring ℚ :=
    { carrier := {x : ℚ | IsPadicZeroMod p 0 x}
      mul_mem' := fun {x y} hx hy =>
        show IsPadicZeroMod p 0 (x * y) by simpa only [zero_add] using isPadicZeroMod_mul hx hy
      one_mem' := isPadicZeroMod_one p
      add_mem' := fun hx hy => isPadicZeroMod_add hx hy
      zero_mem' := isPadicZeroMod_zero p 0
      neg_mem' := fun hx => isPadicZeroMod_neg hx }
  have mP : (p : ℚ) ∈ R0 := isPadicZeroMod_nat p p
  have mn : (n : ℚ) ∈ R0 := isPadicZeroMod_nat p n
  have mr : (r : ℚ) ∈ R0 := isPadicZeroMod_nat p r
  have mCn : Cn ∈ R0 := isPadicZeroMod_of_int p _
  have mCnp : Cnp ∈ R0 := isPadicZeroMod_of_int p _
  have mPn : Pn ∈ R0 := hPn0
  have mPdi : Pd⁻¹ ∈ R0 := hPd_inv
  have mHr1 : Hr1 ∈ R0 := hHr1_0
  have mH2r : H2r ∈ R0 := hH2r_0
  have mδ : δ ∈ R0 := hδ0
  have mul0_2 : ∀ {c z : ℚ}, c ∈ R0 → IsPadicZeroMod p 2 z → IsPadicZeroMod p 2 (c * z) :=
    fun hc hz => by simpa only [zero_add] using isPadicZeroMod_mul hc hz
  have p2_mul : ∀ {c : ℚ}, c ∈ R0 → IsPadicZeroMod p 2 (c * (p : ℚ) ^ 2) :=
    fun hc => mul0_2 hc (by simpa only [← sq] using isPadicZeroMod_mul hp1 hp1)
  set Qr : ℚ := Cnp * Pn ^ 2 / Pd
  have mQr : Qr ∈ R0 := by
    simp only [Qr, div_eq_mul_inv]
    exact R0.mul_mem (R0.mul_mem mCnp (R0.pow_mem mPn 2)) mPdi
  have hQr_mod2 : IsPadicZeroMod p 2 (Qr - Cn * (1 + 2 * (n : ℚ) * (p : ℚ) * δ)) := by
    have hr : Qr - Cn * (1 + 2 * (n : ℚ) * (p : ℚ) * δ) =
        (Pd⁻¹ * Pn ^ 2) * (Cnp - Cn) +
        (Pd⁻¹ * Cn * (Pn + 1 - (n : ℚ) * (p : ℚ) * Hr1)) * (Pn - (1 - (n : ℚ) * (p : ℚ) * Hr1)) -
        (Pd⁻¹ * Cn * (1 + 2 * (n : ℚ) * (p : ℚ) * δ)) * (Pd - (1 - 2 * (n : ℚ) * (p : ℚ) * H2r)) +
        (Pd⁻¹ * Cn * (n : ℚ) ^ 2 * (Hr1 ^ 2 + 4 * δ * H2r)) * (p : ℚ) ^ 2 := by
      have hPd_nz : Pd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => by
        rw [Finset.mem_Icc] at hj
        have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have hltj : (j : ℚ) < 2 * ((n * p : ℕ) : ℚ) := by
          exact_mod_cast (by
            have : 1 * p ≤ n * p := Nat.mul_le_mul_right p hn
            omega : j < 2 * (n * p))
        intro h0
        have : (j : ℚ) = 2 * ((n * p : ℕ) : ℚ) := by push_cast at h0 ⊢; field_simp at h0; linarith
        linarith
      simp only [Qr, δ]; field_simp; ring
    rw [hr]
    have mPdiCn : Pd⁻¹ * Cn ∈ R0 := R0.mul_mem mPdi mCn
    have t1 : IsPadicZeroMod p 2 ((Pd⁻¹ * Pn ^ 2) * (Cnp - Cn)) :=
      mul0_2 (R0.mul_mem mPdi (R0.pow_mem mPn 2)) hcb_mod2
    have t2 : IsPadicZeroMod p 2
        ((Pd⁻¹ * Cn * (Pn + 1 - (n : ℚ) * (p : ℚ) * Hr1)) *
          (Pn - (1 - (n : ℚ) * (p : ℚ) * Hr1))) :=
      mul0_2 (R0.mul_mem mPdiCn (R0.sub_mem (R0.add_mem mPn R0.one_mem)
        (R0.mul_mem (R0.mul_mem mn mP) mHr1))) hPn2
    have t3 : IsPadicZeroMod p 2
        ((Pd⁻¹ * Cn * (1 + 2 * (n : ℚ) * (p : ℚ) * δ)) *
          (Pd - (1 - 2 * (n : ℚ) * (p : ℚ) * H2r))) :=
      mul0_2 (R0.mul_mem mPdiCn (R0.add_mem R0.one_mem
        (R0.mul_mem (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 2) mn) mP) mδ))) hPd2
    have t4 : IsPadicZeroMod p 2
        ((Pd⁻¹ * Cn * (n : ℚ) ^ 2 * (Hr1 ^ 2 + 4 * δ * H2r)) * (p : ℚ) ^ 2) :=
      p2_mul (R0.mul_mem (R0.mul_mem mPdiCn (R0.pow_mem mn 2))
        (R0.add_mem (R0.pow_mem mHr1 2)
          (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 4) mδ) mH2r)))
    exact isPadicZeroMod_add (isPadicZeroMod_sub (isPadicZeroMod_add t1 t2) t3) t4
  -- Cube and multiply by `21*(n*p - r) + 8` modulo `p ^ 2`.
  have hcube_mod2 : IsPadicZeroMod p 2
      (-(21 * ((n : ℚ) * (p : ℚ) - (r : ℚ)) + 8) * Qr ^ 3 -
        Cn ^ 3 * ((21 * (r : ℚ) - 8) +
          6 * (n : ℚ) * (p : ℚ) * ((21 * (r : ℚ) - 8) * δ - 7 / 2))) := by
    set Y : ℚ := Cn * (1 + 2 * (n : ℚ) * (p : ℚ) * δ)
    have mY : Y ∈ R0 := R0.mul_mem mCn
      (R0.add_mem R0.one_mem
        (R0.mul_mem (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 2) mn) mP) mδ))
    have hr : -(21 * ((n : ℚ) * (p : ℚ) - (r : ℚ)) + 8) * Qr ^ 3 -
        Cn ^ 3 * ((21 * (r : ℚ) - 8) +
          6 * (n : ℚ) * (p : ℚ) * ((21 * (r : ℚ) - 8) * δ - 7 / 2)) =
        (-(21 * ((n : ℚ) * (p : ℚ) - (r : ℚ)) + 8) * (Qr ^ 2 + Qr * Y + Y ^ 2)) * (Qr - Y) +
        (Cn ^ 3 * (n : ℚ) ^ 2 *
          ((21 * (r : ℚ) - 8) * (12 * δ ^ 2 + 8 * (n : ℚ) * (p : ℚ) * δ ^ 3) -
            21 * (6 * δ + 12 * (n : ℚ) * (p : ℚ) * δ ^ 2 +
              8 * (n : ℚ) ^ 2 * (p : ℚ) ^ 2 * δ ^ 3))) * (p : ℚ) ^ 2 := by
      simp only [Y]; ring
    rw [hr]
    refine isPadicZeroMod_add ?_ ?_
    · refine mul0_2 ?_ hQr_mod2
      have m21 : -(21 * ((n : ℚ) * (p : ℚ) - (r : ℚ)) + 8) ∈ R0 :=
        R0.neg_mem (R0.add_mem (R0.mul_mem (isPadicZeroMod_ofNat p 21)
          (R0.sub_mem (R0.mul_mem mn mP) mr)) (isPadicZeroMod_ofNat p 8))
      have mqy : Qr ^ 2 + Qr * Y + Y ^ 2 ∈ R0 :=
        R0.add_mem (R0.add_mem (R0.pow_mem mQr 2) (R0.mul_mem mQr mY)) (R0.pow_mem mY 2)
      exact R0.mul_mem m21 mqy
    · refine p2_mul ?_
      have m12np : 12 * (n : ℚ) * (p : ℚ) ∈ R0 :=
        R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 12) mn) mP
      have m21r : 21 * (r : ℚ) - 8 ∈ R0 :=
        R0.sub_mem (R0.mul_mem (isPadicZeroMod_ofNat p 21) mr) (isPadicZeroMod_ofNat p 8)
      have ma : 12 * δ ^ 2 + 8 * (n : ℚ) * (p : ℚ) * δ ^ 3 ∈ R0 :=
        R0.add_mem (R0.mul_mem (isPadicZeroMod_ofNat p 12) (R0.pow_mem mδ 2))
          (R0.mul_mem (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 8) mn) mP) (R0.pow_mem mδ 3))
      have mb : 6 * δ + 12 * (n : ℚ) * (p : ℚ) * δ ^ 2 +
          8 * (n : ℚ) ^ 2 * (p : ℚ) ^ 2 * δ ^ 3 ∈ R0 :=
        R0.add_mem (R0.add_mem (R0.mul_mem (isPadicZeroMod_ofNat p 6) mδ)
          (R0.mul_mem m12np (R0.pow_mem mδ 2)))
          (R0.mul_mem (R0.mul_mem (R0.mul_mem (isPadicZeroMod_ofNat p 8) (R0.pow_mem mn 2))
            (R0.pow_mem mP 2)) (R0.pow_mem mδ 3))
      exact R0.mul_mem (R0.mul_mem (R0.pow_mem mCn 3) (R0.pow_mem mn 2))
        (R0.sub_mem (R0.mul_mem m21r ma) (R0.mul_mem (isPadicZeroMod_ofNat p 21) mb))
  -- Multiply by `(n * p)^3 / (r^3 * C(2*r, r)^3)` (valuation `≥ 3`) to reach `mod p ^ 5`.
  have hden := coprime_r_centralBinom hp hr.1 h2r_lt
  have hnp3 : IsPadicZeroMod p 3 ((n : ℚ) ^ 3 * (p : ℚ) ^ 3 /
      ((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)) := by
    have hp3 : IsPadicZeroMod p 3 ((p : ℚ) ^ 3) := by
      simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hp1
    rw [div_eq_mul_inv, mul_comm _ (_⁻¹), ← mul_assoc]
    simpa only [zero_add] using
      isPadicZeroMod_mul (R0.mul_mem hden (R0.pow_mem mn 3)) hp3
  have h5 := isPadicZeroMod_mul hnp3 hcube_mod2
  rw [hcb_back (n * p) r hr.1 hrN, Nat.cast_sub hrN, Nat.cast_mul]
  convert h5 using 1
  simp only [Qr, Cnp, Cn, Pn, Pd, δ, H2r, Hr1]
  push_cast; ring

/-- Supercongruence for the `(p - 1) / 3` truncation of Kam Cheong Au's harmonic `ζ(3)` companion
series: for every prime `p ≡ 1 (mod 3)`, `auHarmonicThirdSum p ≡ H_{p - 1}^{(2)} / (2 * p)
(mod p)` in `ℤ_{(p)}`. -/
theorem au_harmonic_third_supercongruence (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    IsPadicZeroMod p 1 (auHarmonicThirdSum p - genHarmonic 2 (p - 1) / (2 * (p : ℚ))) := by
  have hp7 : 7 ≤ p := prime_ge_seven_of_mod3_eq1 hp hmod
  -- Specialize `sun_full_block_supercongruence` and `sun_tail_third_mod_p5` to `n = 1`.
  have hfb := (sun_full_block_supercongruence p 1 hp (by omega) le_rfl).1
  have htl := sun_tail_third_mod_p5 hp hmod 1 le_rfl
  simp only [one_mul, Nat.sub_self, zero_mul, zero_add, Nat.cast_one, one_pow,
    show Nat.choose (2 * 1) 1 = 2 from rfl] at hfb htl
  rw [show ((2 : ℕ) : ℚ) ^ 3 = 8 by norm_num] at hfb htl
  simp only [mul_one] at hfb htl
  have hS0 : sunCubicSum 0 = 8 := by unfold sunCubicSum; norm_num
  rw [hS0] at hfb
  have hsun : IsPadicZeroMod p 5
      (((sunCubicSum ((2 * p - 2) / 3) - 8 * (p : ℤ) : ℤ) : ℚ)) := by
    have hs := sun_supercongruence_odd p 1 hp (by omega) le_rfl (by simpa only [pow_one] using hmod)
    simp only [pow_one, show 2 * p / 3 = (2 * p - 2) / 3 by omega, show 1 + 4 = 5 from rfl] at hs
    exact isPadicZeroMod_intCast p 5 _ (Int.modEq_iff_dvd.mp hs.symm)
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  have hzeil : IsPadicZeroMod p 5 (8 * (p : ℚ) ^ 3 * zeilbergerThirdSum p) := by
    have hp3 : IsPadicZeroMod p 3 ((p : ℚ) ^ 3) := by
      simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hp1
    rw [mul_assoc]
    simpa only [zero_add] using isPadicZeroMod_mul (isPadicZeroMod_ofNat p 8)
      (isPadicZeroMod_mul hp3 (zeilberger_third_supercongruence p hp hmod))
  have h48 : IsPadicZeroMod p 5
      (48 * ((p : ℚ) ^ 4 * (auHarmonicThirdSum p - genHarmonic 2 (p - 1) / (2 * (p : ℚ))))) := by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hr : 48 * ((p : ℚ) ^ 4 * (auHarmonicThirdSum p - genHarmonic 2 (p - 1) / (2 * (p : ℚ)))) =
        (((sunCubicSum (p - 1) - (p : ℤ) * 8 : ℤ) : ℚ) -
          3 * (p : ℚ) ^ 3 * genHarmonic 2 (p - 1) * 8) -
        (((sunCubicSum (p - 1) - sunCubicSum ((2 * p - 2) / 3) : ℤ) : ℚ) -
          ((p : ℚ) ^ 3 * 8 * zeilbergerThirdSum p +
            6 * (p : ℚ) ^ 4 * 8 * auHarmonicThirdSum p)) -
        (((sunCubicSum ((2 * p - 2) / 3) - 8 * (p : ℤ) : ℤ) : ℚ)) -
        (8 * (p : ℚ) ^ 3 * zeilbergerThirdSum p) := by
      push_cast; field_simp; ring
    rw [hr]
    exact isPadicZeroMod_sub (isPadicZeroMod_sub (isPadicZeroMod_sub hfb htl) hsun) hzeil
  have hinv48 : IsPadicZeroMod p 0 ((48 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 48 (by norm_num) (by
      have h2 : IsCoprime (p : ℤ) 2 :=
        (coprime_prime_of_ge5 hp (by omega)).1
      have h3 : IsCoprime (p : ℤ) 3 :=
        (coprime_prime_of_ge5 hp (by omega)).2.1
      simpa only [show (2 : ℤ) ^ 4 * 3 = 48 by norm_num] using
        (IsCoprime.pow_right (n := 4) h2).mul_right h3)
  have hp4 : IsPadicZeroMod p 5
      ((p : ℚ) ^ 4 * (auHarmonicThirdSum p - genHarmonic 2 (p - 1) / (2 * (p : ℚ)))) := by
    simpa only [zero_add, inv_mul_cancel_left₀ (by norm_num : (48 : ℚ) ≠ 0)] using
      isPadicZeroMod_mul hinv48 h48
  exact isPadicZeroMod_div_p hp.ne_zero (isPadicZeroMod_div_p hp.ne_zero
    (isPadicZeroMod_div_p hp.ne_zero (isPadicZeroMod_div_p hp.ne_zero
      (by simpa only [show (p : ℚ) ^ 4 = (p : ℚ) * ((p : ℚ) * ((p : ℚ) * (p : ℚ))) by ring,
        mul_assoc] using hp4))))

/-- Bernoulli-number form of the harmonic `(p - 1) / 3` supercongruence: for every prime
`p ≡ 1 (mod 3)`, `auHarmonicThirdSum p ≡ B_{p - 3} / 3 (mod p)` in `ℤ_{(p)}`. -/
theorem au_harmonic_third_bernoulli_supercongruence (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    IsPadicZeroMod p 1 (auHarmonicThirdSum p - bernoulli (p - 3) / 3) := by
  have hp7 : 7 ≤ p := prime_ge_seven_of_mod3_eq1 hp hmod
  have h1 := au_harmonic_third_supercongruence p hp hmod
  have h2 := genHarmonic_two_mod_p_sq_bernoulli hp (by omega)
  have hinv2 : IsPadicZeroMod p 0 ((2 : ℚ)⁻¹) :=
    isPadicZeroMod_inv_of_coprime p 2 (by norm_num) (coprime_prime_of_ge5 hp (by omega)).1
  have h2' :
      IsPadicZeroMod p 1 (genHarmonic 2 (p - 1) / (2 * (p : ℚ)) - bernoulli (p - 3) / 3) := by
    refine isPadicZeroMod_div_p hp.ne_zero ?_
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [show (p : ℚ) * (genHarmonic 2 (p - 1) / (2 * (p : ℚ)) - bernoulli (p - 3) / 3) =
      (2 : ℚ)⁻¹ * (genHarmonic 2 (p - 1) - 2 / 3 * (p : ℚ) * bernoulli (p - 3)) by
      field_simp]
    simpa only [zero_add] using isPadicZeroMod_mul hinv2 h2
  simpa only [sub_add_sub_cancel] using isPadicZeroMod_add h1 h2'

/-- Universal all-`J` lifting of Zhi-Wei Sun's prime supercongruence: for every prime
`p ≡ 1 (mod 3)` and every `J : ℕ`,
`S(J * p + (2 * p - 2) / 3) ≡ p * S(J) (mod p ^ 5)` (with `J = 0` recovering
`S((2 * p - 2) / 3) ≡ 8 * p (mod p ^ 5)` since `S(0) = 8`). -/
theorem sun_lifting_supercongruence (p J : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    sunCubicSum (J * p + (2 * p - 2) / 3) ≡ (p : ℤ) * sunCubicSum J [ZMOD (p : ℤ) ^ 5] := by
  have hp7 : 7 ≤ p := prime_ge_seven_of_mod3_eq1 hp hmod
  symm
  rw [Int.modEq_iff_dvd]
  refine isPadicZeroMod_intCast_dvd ?_
  set n : ℕ := J + 1
  have hfb := (sun_full_block_supercongruence p n hp (by omega) (Nat.succ_pos J)).1
  have htl := sun_tail_third_mod_p5 hp hmod n (Nat.succ_pos J)
  simp only [n, Nat.add_sub_cancel] at hfb htl
  have hp1 : IsPadicZeroMod p 1 (p : ℚ) := by
    simpa only [Int.cast_natCast] using
      isPadicZeroMod_intCast p 1 (p : ℤ) (by simp only [pow_one]; exact dvd_refl _)
  set C : ℚ := ((J + 1 : ℕ) : ℚ) ^ 3 * (Nat.choose (2 * (J + 1)) (J + 1) : ℚ) ^ 3
  have hC0 : IsPadicZeroMod p 0 C := by
    rw [show C = ((((J + 1 : ℕ) : ℤ) ^ 3 *
      (Nat.choose (2 * (J + 1)) (J + 1) : ℤ) ^ 3 : ℤ) : ℚ) by simp only [C]; push_cast; rfl]
    exact isPadicZeroMod_of_int p _
  have hz5 : IsPadicZeroMod p 5 (C * ((p : ℚ) ^ 3 * zeilbergerThirdSum p)) := by
    have hp3 : IsPadicZeroMod p 3 ((p : ℚ) ^ 3) := by
      simpa only [show 3 * 1 = 3 from rfl] using isPadicZeroMod_pow 3 hp1
    simpa only [zero_add] using isPadicZeroMod_mul hC0
      (isPadicZeroMod_mul hp3 (zeilberger_third_supercongruence p hp hmod))
  have ha5 : IsPadicZeroMod p 5
      (6 * ((J + 1 : ℕ) : ℚ) * C *
        ((p : ℚ) ^ 4 * (auHarmonicThirdSum p - genHarmonic 2 (p - 1) / (2 * (p : ℚ))))) := by
    have hp4 : IsPadicZeroMod p 4 ((p : ℚ) ^ 4) := by
      simpa only [show 4 * 1 = 4 from rfl] using isPadicZeroMod_pow 4 hp1
    have hc : IsPadicZeroMod p 0 (6 * ((J + 1 : ℕ) : ℚ) * C) :=
      isPadicZeroMod_mul ((by simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
          isPadicZeroMod_of_int p (6 * ((J + 1 : ℕ) : ℤ)))) hC0
    simpa only [zero_add] using isPadicZeroMod_mul hc
      (isPadicZeroMod_mul hp4 (au_harmonic_third_supercongruence p hp hmod))
  have hcomb := isPadicZeroMod_sub (isPadicZeroMod_sub (isPadicZeroMod_sub hfb htl) hz5) ha5
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  convert hcomb using 1
  simp only [C]; push_cast; field_simp; ring

/-! ### Section 7: Elementary parity characterization of the quotient `b(n)` -/

/-- Hockey-stick sum `∑_{k = 0}^{n - 1} binom(n - 1 + k, k) = binom(2 * n - 1, n - 1)` (`n ≥ 1`). -/
private lemma hockey_stick_central (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, Nat.choose (n - 1 + k) k) = Nat.choose (2 * n - 1) (n - 1) := by
  have hgen : ∀ (m r : ℕ),
      (∑ k ∈ Finset.range (r + 1), Nat.choose (m + k) k) = Nat.choose (m + r + 1) r := by
    intro m r
    induction r with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero, Nat.choose_zero_right]
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, show m + (s + 1) + 1 = (m + s + 1) + 1 by omega,
        Nat.choose_succ_succ, show m + (s + 1) = m + s + 1 by omega]
  simpa only [show n - 1 + 1 = n by omega, show n - 1 + (n - 1) + 1 = 2 * n - 1 by omega] using
    hgen (n - 1) (n - 1)

/-- Elementary parity companion from Zhi-Wei Sun's entry OEIS A173774: for every `n ≥ 1`,
the quotient `b(n) = a(n) / (4 * binom(2 * n, n))` is odd if and only if `n` is a power of `2`. -/
theorem quotient_odd_iff_isPowTwo (n : ℕ) (hn : 1 ≤ n) :
    Odd (sunQuotient n) ↔ ∃ r : ℕ, n = 2 ^ r := by
  -- 1. `sunQuotient n ≡ C(2*n - 1, n - 1) (mod 2)` since `x ^ 2 ≡ x (mod 2)`.
  have hmod2 : sunQuotient n % 2 = Nat.choose (2 * n - 1) (n - 1) % 2 := by
    rw [← hockey_stick_central n hn]
    unfold sunQuotient
    have hsq : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := fun x => by
      rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
      · rw [show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hsq _
  -- 2. Since `C(2*n, n) = 2 * C(2*n - 1, n - 1)`, `Odd (C(2*n - 1, n - 1))` iff
  --    `(C(2*n, n)).factorization 2 = 1`.
  have hodd_iff_fac : Odd (sunQuotient n) ↔ (Nat.choose (2 * n) n).factorization 2 = 1 := by
    rw [Nat.odd_iff, hmod2]
    set h : ℕ := Nat.choose (2 * n - 1) (n - 1)
    have hpos : h ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hc : Nat.choose (2 * n) n = 2 * h := choose_two_mul_eq_two_mul n hn
    rw [hc, Nat.factorization_mul (by omega) hpos, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    have h0 : h.factorization 2 = 0 ↔ h % 2 = 1 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.prime_two, not_true_eq_false, hpos, or_false, false_or,
        Nat.dvd_iff_mod_eq_zero]
      omega
    constructor
    · intro h1; rw [h0.mpr h1]
    · intro h1; exact h0.mp (by omega)
  rw [hodd_iff_fac]
  -- 3. By Kummer (`Nat.factorization_choose'`), `(C(2*n, n)).factorization 2` equals the number of
  --    indices `i ≥ 1` with the `(i - 1)`-th binary digit `(n / 2^(i - 1)) % 2 = 1`.
  set B : ℕ := Nat.log 2 (2 * n) + 2
  have hfac := Nat.factorization_choose Nat.prime_two (by omega : n ≤ 2 * n)
    (by omega : Nat.log 2 (2 * n) < B)
  simp only [show 2 * n - n = n by omega, ← two_mul] at hfac
  rw [hfac]
  set S : Finset ℕ := (Finset.Ico 1 B).filter (fun i => 2 ^ i ≤ 2 * (n % 2 ^ i))
  have hmem_S : ∀ i : ℕ, i ∈ S ↔ 1 ≤ i ∧ (n / 2 ^ (i - 1)) % 2 = 1 := by
    intro i
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    have hbit : ∀ k : ℕ, 1 ≤ k → (2 ^ k ≤ 2 * (n % 2 ^ k) ↔ (n / 2 ^ (k - 1)) % 2 = 1) := by
      intro k hk
      set d : ℕ := 2 ^ (k - 1)
      have hd_pos : 0 < d := pow_pos (by omega) _
      have h2k : 2 ^ k = 2 * d := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      have hrem : n % (2 * d) = d * ((n / d) % 2) + n % d := by
        have h1 := Nat.div_add_mod n d
        have h2 := Nat.div_add_mod (n / d) 2
        have hn_eq : n = (2 * d) * ((n / d) / 2) + (d * ((n / d) % 2) + n % d) := by nlinarith
        have hlt : d * ((n / d) % 2) + n % d < 2 * d := by
          have : (n / d) % 2 ≤ 1 := by omega
          have : n % d < d := Nat.mod_lt n hd_pos
          nlinarith
        conv_lhs => rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hlt_d : n % d < d := Nat.mod_lt n hd_pos
      have h01 : (n / d) % 2 = 0 ∨ (n / d) % 2 = 1 := by omega
      rw [h2k, hrem]
      rcases h01 with h0 | h1
      · simp only [h0, mul_zero, zero_add]; omega
      · rw [h1, mul_one]; omega
    constructor
    · rintro ⟨⟨hi1, _⟩, hci⟩
      exact ⟨hi1, (hbit i hi1).mp hci⟩
    · rintro ⟨hi1, hbi⟩
      refine ⟨⟨hi1, ?_⟩, (hbit i hi1).mpr hbi⟩
      by_contra hge
      have hle : B - 1 ≤ i - 1 := by omega
      have hpow_gt : 2 * n < 2 ^ (B - 1) := Nat.lt_pow_succ_log_self (by omega) (2 * n)
      have hn_lt : n < 2 ^ (i - 1) :=
        lt_of_lt_of_le (by omega : n < 2 ^ (B - 1)) (Nat.pow_le_pow_right (by omega) hle)
      rw [Nat.div_eq_of_lt hn_lt] at hbi
      omega
  -- 4. `S.card = 1 ↔ ∃ r, n = 2 ^ r`.
  constructor
  · intro hcard
    rcases Finset.card_eq_one.mp hcard with ⟨i0, hi0⟩
    have hmem0 : i0 ∈ S := by rw [hi0]; exact Finset.mem_singleton_self i0
    rcases (hmem_S i0).mp hmem0 with ⟨hi0_1, hbit0⟩
    -- Prove `n = 2 ^ (i0 - 1)` by showing `i0 - 1` is the minimum AND maximum set bit of `n`.
    set r : ℕ := i0 - 1
    refine ⟨r, ?_⟩
    -- First, `2 ^ r ∣ n` (if `v := n.factorization 2 < r`, then `v + 1 ∈ S` with `v + 1 ≠ i0`).
    set v : ℕ := n.factorization 2
    rcases Nat.ordProj_dvd n 2 with ⟨u, hu⟩
    change n = 2 ^ v * u at hu
    have hu_odd : u % 2 = 1 := by
      by_contra hev
      have h2u : 2 ∣ u := by omega
      rcases h2u with ⟨w, rfl⟩
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp
        ⟨w, by rw [hu, pow_succ, mul_assoc]⟩
      omega
    have hv_in : v + 1 ∈ S := by
      rw [hmem_S]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel, hu, Nat.mul_div_cancel_left u (pow_pos (by omega) v), hu_odd]
    have hvr : v = r := by
      have : v + 1 = i0 := Finset.mem_singleton.mp (hi0 ▸ hv_in)
      omega
    -- Second, `u = 1` (if `u ≥ 3`, then `r + Nat.log 2 u + 1 ∈ S` with `Nat.log 2 u ≥ 1`).
    have hu1 : u = 1 := by
      by_contra hne
      have hu2 : 2 ≤ u := by
        by_contra hlt; have hu0 : u = 0 := by omega
        simp only [hu0, mul_zero] at hu; omega
      set L : ℕ := Nat.log 2 u
      have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by simpa only [pow_one] using hu2)
      have hu_div : u / 2 ^ L = 1 := by
        have hlo : 2 ^ L ≤ u := Nat.pow_log_le_self 2 (by omega)
        have hhi : u < 2 * 2 ^ L := by
          simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) u
        have hpos : 0 < 2 ^ L := pow_pos (by omega) L
        exact Nat.le_antisymm (by rw [Nat.div_le_iff_le_mul_add_pred hpos]; omega)
          ((Nat.le_div_iff_mul_le hpos).mpr (by omega))
      have htop_in : r + L + 1 ∈ S := by
        rw [hmem_S]
        refine ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel, hu, hvr, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel_left u (pow_pos (by omega) r), hu_div]
      have : r + L + 1 = i0 := Finset.mem_singleton.mp (hi0 ▸ htop_in)
      omega
    rw [hu, hvr, hu1, mul_one]
  · rintro ⟨r, rfl⟩
    have hSeq : S = {r + 1} := by
      ext i
      rw [Finset.mem_singleton, hmem_S]
      constructor
      · rintro ⟨hi1, hbi⟩
        rcases lt_trichotomy (i - 1) r with hlt | heq | hgt
        · have : 2 ^ r = 2 ^ (i - 1) * (2 * 2 ^ (r - (i - 1) - 1)) := by
            rw [← mul_assoc, ← pow_succ, ← pow_add,
              show i - 1 + 1 + (r - (i - 1) - 1) = r by omega]
          rw [this, Nat.mul_div_cancel_left _ (pow_pos (by omega) _), Nat.mul_mod_right] at hbi
          omega
        · omega
        · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hgt)] at hbi
          omega
      · rintro rfl
        rw [Nat.add_sub_cancel, Nat.div_self (pow_pos (by omega) r)]
        exact ⟨by omega, rfl⟩
    rw [hSeq, Finset.card_singleton]

end OeisA173774

end
