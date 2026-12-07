import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ZetaValues

-- Step PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1
-- Credit: @mt211211
-- Proof: B_{2k} ≠ 0 because ζ(2k) = (-1)^(k+1) 2^(2k-1) π^(2k) B_{2k} / (2k)! is a sum of
-- nonnegative terms whose first term is 1 (Mathlib `hasSum_zeta_nat`). Hence the numerator of
-- |4 B_{2k} / k| is nonzero, and 2^(2k-2) ≥ 4, 2^(2k-1) - 1 ≥ 7 give 4 * 7 * 1 / 2 + 1 = 15.

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1.H1 := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hB : bernoulli (2 * k) ≠ 0 := by
    intro h0
    have hs := hasSum_zeta_nat hk0
    rw [h0] at hs
    simp only [Rat.cast_zero, mul_zero, zero_div] at hs
    have h1 := le_hasSum hs 1 (fun j _ => by positivity)
    norm_num at h1
  have hq : |4 * bernoulli (2 * k) / (k : ℚ)| ≠ 0 := by
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
    exact abs_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hB) hk')
  have hnum : 1 ≤ (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
  have ha : 4 ≤ 2 ^ (2 * k - 2) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 8 ≤ 2 ^ (2 * k - 1) :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h28 : 28 ≤ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs :=
    calc 28 = 4 * 7 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) hnum
  omega
