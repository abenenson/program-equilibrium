module

public import ProgramEquilibrium.AdaptiveCopy

/-! # An adaptive two-call program within its expected budget -/

@[expose] public section
namespace ProgramEquilibrium.AdaptiveExample
open Finset
open scoped ENNReal

/-- Only player zero may call player one. -/
def graph : Network 2 := fun x j ↦ x = 0 ∧ j = 1

noncomputable def coin (p : ℝ) (hp : p < 1) : PMF Bool :=
  let w := ENNReal.ofReal (p/2)
  PMF.ofFintype (fun b ↦ if b then w else 1-w) (by
    have h : w ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    simp [add_tsub_cancel_of_le h])

/-- With probability p/2, the first player calls its peer. A contributing first reply
triggers another call whose reply becomes the root outcome. The peer always contributes. -/
noncomputable def programs (p : ℝ) (hp : p < 1) : Profile graph := fun x s ↦
  if hx : x = 0 then
    if s = 0 then (coin p hp).map fun b ↦ if b then
      .call 1 ⟨hx,rfl⟩ (fun a ↦ if a then 1 else 3) else .finish true
    else if s = 1 then PMF.pure (.call 1 ⟨hx,rfl⟩ (fun a ↦ if a then 2 else 3))
    else PMF.pure (.finish (decide (s = 2)))
  else PMF.pure (.finish true)

/-- The branching program's exact direct-call matrix and expected budget. -/
theorem calls (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    (∀ x j, directCalls (openProfile (programs p hp')) x j =
      if x = 0 ∧ j = 1 then ENNReal.ofReal p else 0) ∧
      ExpectedBudget (openProfile (programs p hp')) p := by
  let P := openProfile (programs p hp')
  have peer (a : Bool) : resultMass P (enter 1 []) a = if true = a then 1 else 0 := by
    rw [result_mass_step]
    simp [P, enter, step, openProfile, programs, PMF.pure_map, dispatch]
  let w := fun k : Fin 2 ↦ if k = 1 then (1 : ℝ≥0∞) else 0
  let count := fun s ↦ occupation P (directReward P 0 w) (.running 0 s [])
  have countStep (s) := direct_occupation_step P 0 s w
  have last : count 2 = 0 := by
    rw [show count 2 = _ from countStep 2]
    simp [P, openProfile, programs, PMF.pure_map]
  have second : count 1 = 1 := by
    rw [show count 1 = _ from countStep 1]
    simp [P, openProfile, programs, PMF.pure_map, returned,
      peer, ← show ∀ s, count s = occupation P (directReward P 0 w) (.running 0 s []) from fun _ ↦ rfl,
      last, w]
  have first : count 0 = ENNReal.ofReal p := by
    rw [show count 0 = _ from countStep 0]
    have hdraw : P 0 0 = ((coin p hp').map fun b ↦
        if b then (Instruction.call 1 trivial (fun a ↦ if a then 1 else 3) :
          Instruction (OpenCalls 2) 0) else .finish true) := by
      simp only [P, openProfile, programs, ↓reduceDIte, ↓reduceIte, PMF.map_comp]
      congr 1
      funext b
      cases b <;> rfl
    rw [hdraw, avg_map, avg, tsum_fintype]
    simp only [Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, returned, peer, mul_zero, zero_mul, one_mul,
      zero_add, add_zero, w, coin, PMF.ofFintype_apply]
    change ENNReal.ofReal (p/2) * (1 + count 1) = _
    rw [second, mul_add, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  have allCalls (x j : Fin 2) : directCalls P x j = if x = 0 ∧ j = 1 then ENNReal.ofReal p else 0 := by
    split_ifs with h
    · rcases h with ⟨rfl,rfl⟩
      exact first
    · exact direct_calls_open_profile_zero _ h
  refine ⟨allCalls, fun x ↦ ?_⟩
  change ∑ j, directCalls P x j ≤ _
  by_cases hx : x = 0 <;> simp [allCalls, hx]

end ProgramEquilibrium.AdaptiveExample
