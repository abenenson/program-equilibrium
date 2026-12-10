module

public import ProgramEquilibrium.CircumferenceGap

/-! # An explicit price gap from a failed spanning traversal -/

@[expose] public section
namespace ProgramEquilibrium.Routing
open Finset Function
variable {n : ℕ} {p : ℝ} (Q : Routing (Fin n) p)

/-- Additive gap uniform over all non-Hamiltonian graphs, with loops allowed. -/
noncomputable def uniformGap (n : ℕ) (p : ℝ) : ℝ := (1-p) * (p/(n+1))^(n-1) / n

theorem uniform_gap_pos (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) : 0 < uniformGap n p := by
  unfold uniformGap
  exact div_pos (mul_pos (sub_pos.mpr hp') (pow_pos (div_pos hp (by positivity)) _)) (by positivity)

/-- The mean exposure on every non-Hamiltonian graph falls short by an explicit amount. -/
theorem mean_exposure_le_sub_gap {G : Network n} (hn : 2 ≤ n)
    (hG : ¬ ∃ σ, SpanningCycle G σ) (hedge : ∀ x y, 0 < Q.weight x y → G x y) :
    Q.meanExposure ≤ threshold n p - uniformGap n p := by
  have hn' : 0 < n := by omega
  have hL := cycle_length_bound_of_nonham hn hG
  apply (Q.mean_exposure_le_circumference_gap hn' hL hedge).trans
  apply sub_le_sub_left
  apply le_trans _ (circumference_gap_ge (n := n) (L := n-1) (by omega) (by omega)
    Q.positive.le Q.lt_one.le)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hb : p / (n+1 : ℝ) ≤ p := div_le_self Q.positive.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc
    (1-p)*(p/(n+1))^(n-1) ≤ (1-p)*p^(n-1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg Q.positive.le (by positivity)) hb _) (sub_nonneg.mpr Q.lt_one.le)
    _ = p^(n-1)-p^n := by
      have he : p^n = p^(n-1)*p := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [he]; ring

end ProgramEquilibrium.Routing
