module

public import Mathlib.NumberTheory.Bernoulli

@[expose] public section

namespace OeisA173774

def sunCubicSum (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 0 N, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3

def oeisA173774 (n : ℕ) : ℤ :=
  (∑ k ∈ Finset.range n, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) / (n : ℤ)

def sunQuotient (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.choose (n - 1 + k) k ^ 2

def ratBinom (x : ℚ) (k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (x - (j : ℚ))) / (Nat.factorial k : ℚ)

def genHarmonic (r n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ r

def IsPadicZeroMod (p e : ℕ) (x : ℚ) : Prop :=
  Nat.Coprime p x.den ∧ (p : ℤ) ^ e ∣ x.num

def zeilbergerThirdSum (p : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 ((p - 1) / 3),
    (21 * (r : ℚ) - 8) / ((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)

def auHarmonicThirdSum (p : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 ((p - 1) / 3),
    ((21 * (r : ℚ) - 8) * (genHarmonic 1 (2 * r - 1) - genHarmonic 1 (r - 1)) - 7 / 2) /
      ((r : ℚ) ^ 3 * (Nat.choose (2 * r) r : ℚ) ^ 3)

theorem andersen_factorization (n : ℕ) :
    (∑ k ∈ Finset.range n, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) =
      4 * (n : ℤ) * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) := sorry

theorem oeisA173774_eq_four_mul_centralBinom_mul_quotient (n : ℕ) (hn : 1 ≤ n) :
    oeisA173774 n = 4 * (Nat.choose (2 * n) n : ℤ) * (sunQuotient n : ℤ) := sorry

theorem alternating_binomial_sum_eq_quotient (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N,
      (-1 : ℤ) ^ k * (Nat.choose (2 * N + 1) k : ℤ) * (Nat.choose (N + k) k : ℤ)) =
      (-1 : ℤ) ^ N * (sunQuotient (N + 1) : ℤ) := sorry

theorem second_difference_identity (M : ℕ) :
    3 * (sunQuotient (2 * M + 1) : ℤ) =
      4 * (Nat.choose (5 * M + 1) M : ℤ) - (Nat.choose (8 * M + 1) (4 * M) : ℤ) +
        4 * ((-1 : ℤ) ^ M - 1) * (Nat.choose (2 * M) M : ℤ) +
        ∑ k ∈ Finset.Icc 0 (2 * M),
          ((-1 : ℤ) ^ k * (Nat.choose (2 * M + k) k : ℤ) -
            2 * (Nat.choose M k : ℤ) + (Nat.choose (4 * M + 1) k : ℤ)) ^ 2 := sorry

theorem sun_supercongruence_odd (p a : ℕ) (hp : p.Prime) (hp_odd : p ≠ 2) (ha : 1 ≤ a)
    (hmod : p ^ a % 3 = 1) :
    sunCubicSum (2 * p ^ a / 3) ≡ 8 * (p : ℤ) ^ a [ZMOD (p : ℤ) ^ (a + 4)] := sorry

theorem sun_supercongruence_two_next_term (b : ℕ) (hb : 1 ≤ b) :
    sunCubicSum (2 * 2 ^ (2 * b) / 3) ≡
      8 * (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ (2 * b + 6) [ZMOD (2 : ℤ) ^ (2 * b + 7)] := sorry

theorem sun_supercongruence_two (a : ℕ) (ha : 1 ≤ a) (hmod : 2 ^ a % 3 = 1) :
    sunCubicSum (2 * 2 ^ a / 3) ≡ 8 * (2 : ℤ) ^ a [ZMOD (2 : ℤ) ^ (a + 6)] := sorry

theorem sun_supercongruence (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hmod : p ^ a % 3 = 1) :
    (∑ k ∈ Finset.Icc 0 (2 * p ^ a / 3),
      (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) ≡
      8 * (p : ℤ) ^ a [ZMOD (p : ℤ) ^ ((a : ℤ) + 5 + (-1 : ℤ) ^ p).toNat] := sorry

theorem sun_supercongruence_two_sharp (b : ℕ) (hb : 1 ≤ b) :
    (2 : ℤ) ^ (2 * b + 6) ∣ (sunCubicSum (2 * 2 ^ (2 * b) / 3) - 8 * (2 : ℤ) ^ (2 * b)) ∧
    ¬ (2 : ℤ) ^ (2 * b + 7) ∣ (sunCubicSum (2 * 2 ^ (2 * b) / 3) - 8 * (2 : ℤ) ^ (2 * b)) := sorry

theorem sun_supercongruence_odd_sharp :
    ((7 : ℤ) ^ 5 ∣ (sunCubicSum (2 * 7 ^ 1 / 3) - 8 * (7 : ℤ) ^ 1) ∧
      ¬ (7 : ℤ) ^ 6 ∣ (sunCubicSum (2 * 7 ^ 1 / 3) - 8 * (7 : ℤ) ^ 1)) ∧
    ((5 : ℤ) ^ 6 ∣ (sunCubicSum (2 * 5 ^ 2 / 3) - 8 * (5 : ℤ) ^ 2) ∧
      ¬ (5 : ℤ) ^ 7 ∣ (sunCubicSum (2 * 5 ^ 2 / 3) - 8 * (5 : ℤ) ^ 2)) := sorry

theorem cubic_binomial_sum_identity (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (21 * (k : ℤ) + 8) * (Nat.choose (2 * k) k : ℤ) ^ 3) =
      8 * ∑ s ∈ Finset.range n,
        (2 * (n : ℤ) - 1 - 2 * (s : ℤ)) * (Nat.choose (2 * n - 1) s : ℤ) ^ 3 := sorry

theorem zeilberger_polynomial_deformation (M : ℕ) (x : ℚ) :
    (-1 : ℚ) ^ M *
        (∑ s ∈ Finset.Icc 0 (2 * M),
          (x + (M : ℚ) - 2 * (s : ℚ)) * ratBinom (x + (M : ℚ)) s ^ 3) =
      x - x ^ 3 * ∑ k ∈ Finset.Icc 1 M,
        ((21 * (k : ℚ) - 8) - 6 * x ^ 2 / (k : ℚ) + x ^ 4 / (k : ℚ) ^ 3) /
          ((k : ℚ) ^ 3 * (Nat.choose (2 * k) k : ℚ) ^ 3) *
          ∏ j ∈ Finset.Icc 1 (k - 1), (1 - x ^ 2 / (j : ℚ) ^ 2) ^ 3 := sorry

theorem zeilberger_third_supercongruence (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    IsPadicZeroMod p 2 (zeilbergerThirdSum p) := sorry

theorem sun_full_block_supercongruence (p n : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    IsPadicZeroMod p 5
      (((sunCubicSum (n * p - 1) - (p : ℤ) * sunCubicSum (n - 1) : ℤ) : ℚ) -
        3 * (n : ℚ) ^ 4 * (p : ℚ) ^ 3 * genHarmonic 2 (p - 1) *
          (Nat.choose (2 * n) n : ℚ) ^ 3) ∧
    IsPadicZeroMod p 5
      (((sunCubicSum (n * p - 1) - (p : ℤ) * sunCubicSum (n - 1) : ℤ) : ℚ) -
        2 * (n : ℚ) ^ 4 * (p : ℚ) ^ 4 * bernoulli (p - 3) *
          (Nat.choose (2 * n) n : ℚ) ^ 3) := sorry

theorem au_harmonic_third_supercongruence (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    IsPadicZeroMod p 1 (auHarmonicThirdSum p - genHarmonic 2 (p - 1) / (2 * (p : ℚ))) := sorry

theorem au_harmonic_third_bernoulli_supercongruence (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    IsPadicZeroMod p 1 (auHarmonicThirdSum p - bernoulli (p - 3) / 3) := sorry

theorem sun_lifting_supercongruence (p J : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    sunCubicSum (J * p + (2 * p - 2) / 3) ≡ (p : ℤ) * sunCubicSum J [ZMOD (p : ℤ) ^ 5] := sorry

theorem quotient_odd_iff_isPowTwo (n : ℕ) (hn : 1 ≤ n) :
    Odd (sunQuotient n) ↔ ∃ r : ℕ, n = 2 ^ r := sorry

end OeisA173774

end
