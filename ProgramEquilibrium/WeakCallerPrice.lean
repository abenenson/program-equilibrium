module

public import ProgramEquilibrium.HeterogeneousExample
public import ProgramEquilibrium.AdaptiveCopy

/-! # Program equilibrium on the triangle with unequal budgets -/

@[expose] public section
namespace ProgramEquilibrium.Routing.WeakCaller
open Finset
open scoped ENNReal

abbrev triangle : Network 3 := fun x j ↦ x ≠ j

/-- Individual constraints count all calls issued by the actual policy, including calls
whose replies are ignored. -/
def Feasible (S : Policies triangle) :=
  ∀ x, ∑ j, (route S x j).toReal ≤ (budget x : ℝ)

def SingleSuccessor (S : Policies triangle) :=
  ∃ f : Fin 3 → Fin 3, ∀ x j, j ≠ f x → route S x j = 0

private theorem half_cast : (1/2 : ℝ) = 1/2 := by norm_num

private theorem implement {a : ℝ} (ha : a = (1/2 : ℝ)) (Q : Routing (Fin 3) a)
    (hg : ∀ x j, 0 < Q.weight x j → triangle x j)
    (hbud : ∀ x, ∑ j, Q.weight x j ≤ (budget x : ℝ)) (b c : ℝ) (hb : 0 < b)
    (hc : ∀ i, c/b ≤ Q.exposure i) :
    ∃ S : Policies triangle, Feasible S ∧ Sustains S (1/2) b c ∧
      ∀ x j, route S x j = ENNReal.ofReal (Q.weight x j) := by
  subst a
  let S := Q.copyPolicy (p := (1/2 : ℝ)) triangle
  have hr := Q.route_copy_policy hg
  have hS := Q.budget_copy_policy hg
  have hcoop := Q.cooperates_copy_policy hg
  refine ⟨S,fun x ↦ ?_,⟨hS,hcoop,?_⟩,hr⟩
  · simpa only [S,hr,ENNReal.toReal_ofReal (Q.nonneg ..)] using hbud x
  · apply (nash_iff_exposure S (by norm_num) (by norm_num) hS hcoop hb).mpr
    simpa only [S,Q.copy_routing_copy_policy hg] using hc

/-- On the loopless triangle with budgets (1/16, 1/2, 1/2), exactly the ratios up
to 3/32 are sustainable with at most one successor per row. Allowing random choice
of a neighbor sustains every ratio up to 1/4 against all replacement programs. -/
theorem unequal_budget_prices (b c : ℝ) (hb : 0 < b) :
    ((∃ S : Policies triangle, Feasible S ∧ SingleSuccessor S ∧ Sustains S (1/2) b c) ↔
        c/b ≤ 3/32) ∧
    (c/b ≤ 1/4 → ∃ S : Policies triangle, Feasible S ∧ Sustains S (1/2) b c) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨S,hbud,⟨f,hf⟩,hs,hcoop,hN⟩
    let R := copyRouting S (by norm_num : 0 < (1/2 : ℝ)) (by norm_num) hs
    have hrow (x) : ∑ j, R.weight x j ≤ (budget x : ℝ) :=
      (sum_le_sum fun j _ ↦ copy_weight_le_route S x j).trans (hbud x)
    have hsingle (x j) (hh : j ≠ f x) : R.weight x j = 0 := by
      apply le_antisymm _ (R.nonneg ..)
      exact (copy_weight_le_route S x j).trans_eq (by simp [hf x j hh])
    have small : ∃ i, R.exposure i ≤ 3/32 := by
      clear_value R
      revert R
      rw [half_cast]
      exact fun Q hrow hsingle ↦ single_successor_bound Q hrow f hsingle
    obtain ⟨i,hi⟩ := small
    exact ((nash_iff_exposure S (by norm_num) (by norm_num) hs hcoop hb).mp hN i).trans hi
  · intro h
    obtain ⟨Q,f,hf,hbud,hoff,hex⟩ := single_successor_attains
    obtain ⟨S,hS,hs,hr⟩ := implement half_cast.symm Q (fun x j hp hj ↦ by
      subst j
      rw [hoff x x (Ne.symm (hf x))] at hp
      exact hp.false) hbud b c hb (fun i ↦ h.trans (hex i))
    exact ⟨S,hS,⟨f,fun x j hj ↦ by simp [hr,hoff x j hj]⟩,hs⟩
  · intro h
    obtain ⟨S,hS,hs,_⟩ := implement half_cast.symm splitRouting (fun x j hp hj ↦ by
      subst j
      simp [split_weight] at hp) split_budget b c hb (fun i ↦ h.trans (by
        rw [split_exposure]; split <;> norm_num))
    exact ⟨S,hS,hs⟩

end ProgramEquilibrium.Routing.WeakCaller
