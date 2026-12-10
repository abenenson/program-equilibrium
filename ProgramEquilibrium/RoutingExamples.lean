module

public import ProgramEquilibrium.Unanimity
public import ProgramEquilibrium.BenefitPrice
import Mathlib.Tactic.FinCases

/-! # Exposure and benefit loss on small call networks -/

@[expose] public section
namespace ProgramEquilibrium.Routing
open Finset

/-- The caller spends half its budget on each of its two peers. -/
noncomputable def uniformTriangle (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Routing (Fin 3) p where
  weight x j := if j = x then 0 else p / 2
  nonneg x j := by split <;> positivity
  row_le x := by fin_cases x <;> norm_num [Fin.sum_univ_three]
  positive := hp
  lt_one := hp'

private theorem uniformTriangle_hit {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x i : Fin 3) (hx : x ≠ i) :
    (uniformTriangle p hp hp').firstHit x i = p / (2-p) := by
  let h (y : Fin 3) : ℝ := if y = i then 1 else p / (2-p)
  have scalar : p / 2 + p / 2 * (p / (2-p)) = p / (2-p) := by
    field_simp [show 2-p ≠ 0 by linarith]
    ring
  have fixed := (uniformTriangle p hp hp').first_hit_unique i h (by
    funext y
    fin_cases i <;> fin_cases y <;>
      norm_num [hitStep, uniformTriangle, h, Fin.sum_univ_three, add_comm, scalar])
  simpa [h, hx] using (congrFun fixed x).symm

/-- Each target of the uniformly routed triangle has additive exposure 2p/(2−p). -/
theorem uniform_triangle_exposure {p : ℝ} (hp : 0 < p) (hp' : p < 1) (i : Fin 3) :
    (uniformTriangle p hp hp').exposure i = 2*p/(2-p) := by
  unfold exposure
  rw [sum_congr rfl (fun x hx ↦ uniformTriangle_hit hp hp' x i (ne_of_mem_erase hx))]
  simp [mul_div_assoc]

/-- At budget one half, uniform copy routing loses unanimity with probability 5/9
under constant defection at any target. -/
theorem uniform_triangle_unanimity (i : Fin 3) :
    (uniformTriangle (1/2) (by norm_num) (by norm_num)).unanimityPrice i = 5/9 := by
  unfold unanimityPrice
  rw [prod_congr rfl (fun x hx ↦ congrArg (1 - ·)
    (uniformTriangle_hit (p := 1/2) (by norm_num) (by norm_num) x i (ne_of_mem_erase hx)))]
  norm_num

/-- All leaves call the center with probability p. The center always stops. -/
noncomputable def inwardStar {n : ℕ} (center : Fin n) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    Routing (Fin n) p where
  weight x j := if x = center then 0 else if j = center then p else 0
  nonneg x j := by split_ifs <;> positivity
  row_le x := by by_cases hx : x = center <;> simp [hx, hp.le]
  positive := hp
  lt_one := hp'

/-- The center receives exposure from each of the n−1 leaves, and each leaf has zero exposure. -/
theorem inward_star_exposure {n : ℕ} (center i : Fin n) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (inwardStar center p hp hp').exposure i = if i = center then (n-1 : ℕ)*p else 0 := by
  let Q := inwardStar center p hp hp'
  change Q.exposure i = _
  unfold exposure
  by_cases hi : i = center
  · subst i
    have hit (x) (hx : x ∈ univ.erase center) : Q.firstHit x center = p := by
      rw [Q.first_hit_of_ne (ne_of_mem_erase hx)]
      simp [Q, inwardStar, ne_of_mem_erase hx, ite_mul]
    rw [sum_congr rfl hit]
    simp
  · have hc : Q.firstHit center i = 0 := by
      rw [Q.first_hit_of_ne (Ne.symm hi)]
      simp [Q, inwardStar]
    rw [ite_eq_right hi]
    apply sum_eq_zero
    intro x hx
    by_cases hxc : x = center
    · simpa only [hxc] using hc
    · rw [Q.first_hit_of_ne (ne_of_mem_erase hx)]
      simpa [Q, inwardStar, hxc, ite_mul] using congrArg (p * ·) hc

/-- The thinned loss of a two-peer count benefit on the specified triangle column. -/
noncomputable def triangleLoss (Q : Routing (Fin 3) (1/2)) (i : Fin 3) (s : ℝ) (f : ℕ → ℝ) :=
  thinnedLoss (Q.hitColumn i) (benefitLoss 2 f) 0 s

/-- Thinning the three-cycle at budget one half gives the three benefit-loss curves
for the concave, unanimity and one-of-two quorum benefits, respectively. -/
theorem triangle_loss_curves (Q : Routing (Fin 3) (1/2)) {σ : Equiv.Perm (Fin 3)}
    (hσ : Q.OnCycle σ) (i : Fin 3) (s : ℝ) :
    triangleLoss Q i s (fun j ↦ match j with | 0 => 0 | 1 => 2 | _ => 3) = 3*s/4 + s^2/8 ∧
    triangleLoss Q i s (fun j ↦ if 2 ≤ j then 1 else 0) = 3*s/4 - s^2/8 ∧
    triangleLoss Q i s (fun j ↦ if 1 ≤ j then 1 else 0) = s^2/8 := by
  have order : (range 2).toList.Perm [0,1] := by
    rw [show range 2 = (List.range 2).toFinset by ext; simp]
    exact List.toFinset_toList (List.nodup_range (n := 2))
  have col := (Q.hit_column_on_cycle hσ i).trans (order.map (fun k ↦ (1/2 : ℝ)^(k+1)))
  simp only [triangleLoss, thinnedLoss, count_mean_perm (col.map (s * ·))]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [countMean, benefitLoss] <;> ring

/-- At budget one half each vertex assigns one sixth to each of the other three. -/
noncomputable def uniformFour : Routing (Fin 4) (1/2) where
  weight x j := if j = x then 0 else 1/6
  nonneg x j := by split <;> norm_num
  row_le x := by fin_cases x <;> norm_num [Fin.sum_univ_four]
  positive := by norm_num
  lt_one := by norm_num

/-- Each peer hits a given target with probability one quarter under uniform four-player
routing, giving the copy policy an additive price of three quarters. -/
theorem uniform_four_exposure (i : Fin 4) : uniformFour.exposure i = 3/4 := by
  let h (x : Fin 4) : ℝ := if x = i then 1 else 1/4
  have fixed := uniformFour.first_hit_unique i h (by
    funext x
    fin_cases i <;> fin_cases x <;> norm_num [hitStep, uniformFour, h, Fin.sum_univ_four])
  have hit (x) (hx : x ∈ univ.erase i) : uniformFour.firstHit x i = 1/4 := by
    simpa [h, ne_of_mem_erase hx] using (congrFun fixed x).symm
  rw [exposure, sum_congr rfl hit]
  norm_num

end ProgramEquilibrium.Routing
