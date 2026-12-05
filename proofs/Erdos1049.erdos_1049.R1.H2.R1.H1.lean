import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1
import Mathlib

/-! Tail bound by comparison: d(m) ≤ m, and ∑_{m>N} m rᵐ = r^(N+1)((N+1)(1-r)+r)/(1-r)². -/

namespace OMA.P_Erdos1049_R1_H2_R1_H1

theorem tail (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    let f : ℕ → ℝ := fun n => ((n + 1).divisors.card : ℝ) * r ^ (n + 1)
    let R := (∑' n, f n) - ∑ n ∈ Finset.range N, f n
    0 ≤ R ∧ R ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 := by
  intro f R
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  -- comparison sequence
  let g : ℕ → ℝ := fun n => ((n : ℝ) + 1) * r ^ (n + 1)
  have hfg : ∀ n, f n ≤ g n := by
    intro n
    have hd : ((n + 1).divisors.card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.card_divisors_le_self (n + 1)
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs0 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hg : Summable g := by
    have : Summable (fun n : ℕ => r * ((n : ℝ) * r ^ n) + r * r ^ n) :=
      (hs1.mul_left r).add (hs0.mul_left r)
    refine this.congr fun n => ?_
    simp only [g]; ring
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hfg hg
  have hR : R = ∑' n, f (n + N) := by
    simp only [R]
    rw [← hf.sum_add_tsum_nat_add N]; ring
  rw [hR]
  refine ⟨tsum_nonneg fun n => hf0 _, ?_⟩
  have hgN : Summable (fun n => g (n + N)) := (summable_nat_add_iff N).mpr hg
  calc ∑' n, f (n + N) ≤ ∑' n, g (n + N) :=
        Summable.tsum_le_tsum (fun n => hfg _) ((summable_nat_add_iff N).mpr hf) hgN
    _ = r ^ (N + 1) * (∑' n : ℕ, (n : ℝ) * r ^ n) + r ^ (N + 1) * ((N + 1) * ∑' n : ℕ, r ^ n) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add]
        · congr 1; funext n; simp only [g]; push_cast; ring
        · exact hs1.mul_left _
        · exact (hs0.mul_left _).mul_left _
    _ = r ^ (N + 1) * (r / (1 - r) ^ 2) + r ^ (N + 1) * ((N + 1) * (1 - r)⁻¹) := by
        rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm, tsum_geometric_of_lt_one hr0.le hr1]
    _ ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 := by
        have h1 : 0 < 1 - r := by linarith
        have hp : 0 < r ^ (N + 1) := by positivity
        have e : r ^ (N + 1) * (r / (1 - r) ^ 2) + r ^ (N + 1) * ((N + 1) * (1 - r)⁻¹) =
            r ^ (N + 1) * (r + (N + 1) * (1 - r)) / (1 - r) ^ 2 := by
          field_simp
        rw [e]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_nonneg (mul_nonneg hN hr0.le) hp.le]

end OMA.P_Erdos1049_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H1 := by
  intro r hr0 hr1 N
  exact OMA.P_Erdos1049_R1_H2_R1_H1.tail r hr0 hr1 N
