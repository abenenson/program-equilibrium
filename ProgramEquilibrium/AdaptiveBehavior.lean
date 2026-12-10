module

public import ProgramEquilibrium.FirstCall
public import ProgramEquilibrium.AdaptiveRigidity

/-! # Necessary first-call and reply behavior at either adaptive threshold -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ}

/-- Unconditional probability mass of a first call followed by a failure to contribute
when its reply is C. Failure includes divergence of the resumed parent. -/
noncomputable def lossAfterC (P : Profile G) (x : Fin n) :=
  firstCall P x fun j k ↦ mass P j true * (1 - resultMass P (.running x (k true) []) true)

/-- In a fully cooperating profile, a contributing reply at a first call is followed
almost surely by a contributing root action. -/
theorem loss_after_c_eq_zero (P : Profile G) (hc : Cooperates P) (x : Fin n) :
    lossAfterC P x = 0 := by
  let v := fun s ↦ resultMass P (.running x s []) true
  let w := fun j (k : Bool → ℕ) ↦ mass P j true * (1 - v (k true))
  have hv (c : Config n) : resultMass P c true ≤ 1 :=
    iSup_le fun _ ↦ PMF.coe_le_one _ _
  have hfalse (j) : mass P j false = 0 := by
    apply le_antisymm _ zero_le
    apply (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    simpa only [hc j, zero_add] using mass_add_le_one P j
  have hlocal (t s) : firstCallBy P x w t s + v s ≤ 1 := by
    induction t generalizing s with
    | zero => simpa [firstCallBy] using hv (.running x s [])
    | succ t ih =>
      rw [show v s = _ from result_mass_step P (.running x s []) true]
      simp only [firstCallBy, step, avg_map, ← avg_add]
      apply le_trans _ (avg_const (P x s) 1).le
      apply avg_mono
      intro cmd
      cases cmd with
      | finish b => simpa only [zero_add, dispatch] using hv (.done b)
      | advance u => exact ih u
      | call j hj k =>
        have hg := result_mass_graft P [(x,k)] true (enter j [])
        change resultMass P (enter j [(x,k)]) true = _ at hg
        simp only [returned, result_mass_enter, hfalse, hc j, zero_mul, one_mul, zero_add] at hg
        change w j k + resultMass P (enter j [(x,k)]) true ≤ 1
        rw [hg]
        simp only [w, hc j, one_mul, v, resumeCallers, tsub_add_cancel_of_le (hv _), le_refl]
  apply le_antisymm _ zero_le
  apply iSup_le
  intro t
  apply (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
  have h₀ : v 0 = 1 := hc x
  simpa only [h₀, zero_add] using hlocal t 0

/-- Observable restrictions imposed at equality. The first call goes to the successor
with probability p and the expected count after that call is zero. These implications
also constrain continuations after an honest reply and under constant defection. -/
theorem adaptive_behavior_of_saturation (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hs : AdaptiveSaturation P (expectedRouting (openProfile P) hp hp' h)) :
    ∃ σ, SpanningCycle G σ ∧ ∀ x,
      singleCall (openProfile P) x (σ x) = ENNReal.ofReal p ∧
      firstCall (openProfile P) x (fun _ _ ↦ 1) = ENNReal.ofReal p ∧
      laterCalls (openProfile P) x (fun _ ↦ 1) = 0 ∧ lossAfterC (openProfile P) x = 0 ∧
      (mass (replace (openProfile P) (σ x) (defect _ _)) x true).toReal = 1 - p := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h
  obtain ⟨⟨σ, hG, hσ⟩, he⟩ := hs
  refine ⟨σ, hG, fun x ↦ ?_⟩
  change A.OnCycle σ at hσ
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < n by omega))
  have hx : x ≠ σ x := (hσ.1.apply_ne Set.nontrivial_univ (Set.mem_univ x)).symm
  have hh : A.firstHit x (σ x) = p := by simp [A.first_hit_of_ne hx, hσ.2, ite_mul]
  have hentry : rootEntry M x (σ x) = ENNReal.ofReal p := by
    rw [← hh, ← (he x (σ x)).2, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (entry_prob_le_one ..)
  have hpFirst := hentry ▸ entry_le_first_call M hx
  have htotal := first_call_add_later_le M x (fun _ ↦ 1)
  simp only [mul_one] at htotal
  have hbound := htotal.trans (h x)
  have hfirst := (le_add_right le_rfl).trans hbound |>.antisymm hpFirst
  have hlater : laterCalls M x (fun _ ↦ 1) = 0 := by
    apply le_antisymm _ zero_le
    apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    simpa [hfirst] using hbound
  let good := fun j : Fin n ↦ if j = σ x then (1 : ℝ≥0∞) else 0
  let other := fun j : Fin n ↦ if j = σ x then (0 : ℝ≥0∞) else 1
  have hother : firstCall M x (fun j _ ↦ other j) = 0 := by
    apply le_antisymm _ zero_le
    apply (le_add_right le_rfl).trans (first_call_add_later_le M x other) |>.trans
    apply le_of_eq
    apply sum_eq_zero
    intro j _
    by_cases hj : j = σ x
    · simp [other, hj]
    · have hz : (directCalls M x j).toReal = 0 := by simpa [A, expectedRouting, hj] using hσ.2 x j
      simp [(ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (h.finite x j)]
  have hone : (fun j (_ : Bool → ℕ) ↦ good j + other j) = fun _ _ ↦ 1 := by
    funext j k
    by_cases h : j = σ x <;> simp [good, other, h]
  have hgood := first_call_add M x (fun j _ ↦ good j) (fun j _ ↦ other j)
  rw [hone, hother, add_zero, hfirst] at hgood
  refine ⟨(single_call_of_later_zero M x (σ x) hlater).trans hgood.symm,
    hfirst, hlater, loss_after_c_eq_zero M hc x, ?_⟩
  have hd := (he x (σ x)).1.trans ((he x (σ x)).2.trans hh)
  unfold defectLoss at hd
  linarith

variable {b c : ℝ}

/-- First-call and reply laws for a fully cooperating equilibrium at the additive threshold. -/
theorem adaptive_additive_behavior (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : Nash (openProfile P) b c) (hb : 0 < b) (hT : c / b = threshold n p) :
    ∃ σ, SpanningCycle G σ ∧ ∀ x,
      singleCall (openProfile P) x (σ x) = ENNReal.ofReal p ∧
      firstCall (openProfile P) x (fun _ _ ↦ 1) = ENNReal.ofReal p ∧
      laterCalls (openProfile P) x (fun _ ↦ 1) = 0 ∧ lossAfterC (openProfile P) x = 0 ∧
      (mass (replace (openProfile P) (σ x) (defect _ _)) x true).toReal = 1 - p :=
  adaptive_behavior_of_saturation P hn hp hp' h hc
    (adaptive_additive_rigidity P hn hp hp' h hc hN hb hT)

/-- First-call and reply laws for a fully cooperating equilibrium at the unanimity threshold. -/
theorem adaptive_unanimity_behavior (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : UnanimityNash (openProfile P) b c) (hb : 0 < b) (hU : c / b = unanimityThreshold n p) :
    ∃ σ, SpanningCycle G σ ∧ ∀ x,
      singleCall (openProfile P) x (σ x) = ENNReal.ofReal p ∧
      firstCall (openProfile P) x (fun _ _ ↦ 1) = ENNReal.ofReal p ∧
      laterCalls (openProfile P) x (fun _ ↦ 1) = 0 ∧ lossAfterC (openProfile P) x = 0 ∧
      (mass (replace (openProfile P) (σ x) (defect _ _)) x true).toReal = 1 - p :=
  adaptive_behavior_of_saturation P hn hp hp' h hc
    (adaptive_unanimity_rigidity P hn hp hp' h hc hN hb hU)

end ProgramEquilibrium
