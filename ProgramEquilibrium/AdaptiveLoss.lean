module

public import ProgramEquilibrium.BernoulliTest

/-! # Adaptive missing contributions obey the expected-call inequality -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- In a cooperating profile, a common local program can lose at most its expected
direct-call counts times the corresponding children's missing contribution masses. -/
theorem adaptive_loss_le_direct (P R : Profile G) (hc : Cooperates P) (x : Fin n) (hx : P x = R x) :
    1 - mass R x true ≤ ∑ j, directCalls P x j * (1 - mass R j true) := by
  let w := fun j ↦ 1 - mass R j true
  let cost := fun s ↦ occupation P (directReward P x w) (.running x s [])
  let v := fun s ↦ resultMass R (.running x s []) true
  have hzero (j) : mass P j false = 0 := by
    apply le_antisymm _ zero_le
    apply (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    simpa only [hc j, zero_add] using mass_add_le_one P j
  have hm (j) : mass R j true ≤ 1 := (le_add_self).trans (mass_add_le_one R j)
  have bound (s t) : atTime P (.running x s []) t (.done true) ≤ v s + cost s := by
    induction t generalizing s with
    | zero => simp [PMF.pure_apply]
    | succ t ih =>
      rw [show v s = _ from result_mass_step R _ true, show cost s = _ from direct_occupation_step P x s w,
        at_time_first, PMF.bind_apply]
      change avg (step P _) _ ≤ avg (step R _) _ + _
      simp only [step, avg_map, hx, ← avg_add]
      apply avg_mono
      intro cmd
      cases cmd with
      | finish b => simp [dispatch, PMF.pure_apply]
      | advance u => exact ih u
      | call j hj k =>
        let K : List (Frame n) := [(x,k)]
        have hchild := at_time_graft_le P K t true (fun b ↦ v (k b) + cost (k b))
          (fun b ↦ ih (k b)) (enter j [])
        have hz : atTime P (enter j []) t (.done false) = 0 := le_antisymm
          ((le_iSup (fun u ↦ atTime P (enter j []) u (.done false)) t).trans_eq (hzero j)) zero_le
        rw [hz, zero_mul, zero_add] at hchild
        have hg := result_mass_graft R K true (enter j [])
        change _ ≤ resultMass R (graft K (enter j [])) true +
          (w j + returned P (enter j []) (fun b ↦ cost (k b)))
        rw [hg]
        simp only [returned, result_mass_enter, hc j, hzero j, one_mul, zero_mul, zero_add]
        apply (hchild.trans (mul_le_of_le_one_left (by positivity) (PMF.coe_le_one ..))).trans
        change v (k true) + _ ≤ (_ + mass R j true * v (k true)) + (w j + _)
        have hv : v (k true) ≤ 1 := iSup_le fun _ ↦ PMF.coe_le_one ..
        have hw := mul_le_of_le_one_right (zero_le (a := w j)) hv
        have hid : v (k true) = w j * v (k true) + mass R j true * v (k true) := by
          rw [← add_mul, show w j + mass R j true = 1 from tsub_add_cancel_of_le (hm j), one_mul]
        calc
          _ = (w j * v (k true) + mass R j true * v (k true)) + cost (k true) := congrArg (· + _) hid
          _ ≤ _ := by grw [hw]; ac_nf; gcongr; exact le_self_add
  apply tsub_le_iff_right.mpr
  rw [← occupation_weighted, add_comm]
  exact (hc x).symm.le.trans (iSup_le fun t ↦ bound 0 t)

/-- Missing contribution is bounded entrywise by the replacement's missing mass times
the first-hit probability of the honest expected-call matrix. -/
theorem adaptive_loss_le_scaled_hit (P : Profile G) (i : Fin n) (d : Program G i) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (h : ExpectedBudget P p) (hc : Cooperates P) (x : Fin n) :
    missingProb (replace P i d) x ≤ missingProb (replace P i d) i *
      (expectedRouting P hp hp' h).firstHit x i := by
  let R := replace P i d
  let A := expectedRouting P hp hp' h
  let s := missingProb R
  have hstep (y) (hy : y ≠ i) : s y ≤ ∑ j, A.weight y j * s j := by
    have hm (j) : mass R j true ≤ 1 := le_add_self.trans (mass_add_le_one R j)
    have hw (j) : 1 - mass R j true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hf (j) := ENNReal.mul_ne_top (h.finite y j) (hw j)
    have he := adaptive_loss_le_direct P R hc y (by simp [R,replace,hy])
    have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ hf j) he
    simpa only [s, missingProb, A, expectedRouting, ENNReal.toReal_sum fun j _ ↦ hf j,
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (hm _) ENNReal.one_ne_top, ENNReal.toReal_one] using hr
  let diff := fun y ↦ s y - s i * A.firstHit y i
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨z,hz⟩ := Finite.exists_max diff
  by_contra! hlt
  have hpos : 0 < diff z := (sub_pos.mpr hlt).trans_le (hz x)
  have hzi : z ≠ i := by rintro rfl; simp [diff] at hpos
  have hw := A.weighted_le z hpos.le hz
  change ∑ j, A.weight z j * (s j - s i * A.firstHit j i) ≤ p * diff z at hw
  simp only [mul_sub, mul_left_comm (A.weight z _), sum_sub_distrib, ← mul_sum,
    ← A.first_hit_of_ne hzi] at hw
  have hbound := hstep z hzi
  exact (mul_lt_of_lt_one_left hpos hp').not_ge (by dsimp [diff] at *; linarith)

end ProgramEquilibrium
