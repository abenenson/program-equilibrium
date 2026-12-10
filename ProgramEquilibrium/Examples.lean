module

public import ProgramEquilibrium.CopyCycle
import Mathlib.GroupTheory.Perm.Fin

/-! # Using the cooperation theorem on a directed triangle -/

@[expose] public section
namespace ProgramEquilibrium.Examples

/-- Each player on the triangle can call only its clockwise successor. -/
def triangle : Network 3 := fun x j ↦ j = finRotate 3 x

theorem visits : SpanningCycle triangle (finRotate 3) := by
  apply (spanning_cycle_iff _).mpr
  refine ⟨fun _ ↦ rfl, ?_⟩
  simpa only [← Equiv.Perm.coe_support_eq_set_support, support_finRotate_of_le (by decide : 2 ≤ 3),
    Finset.coe_univ] using (isCycle_finRotate_of_le (by decide : 2 ≤ 3)).isCycleOn

/-- At benefit one and cost three quarters, copying a half-probability call
sustains full cooperation against every unilateral replacement. -/
theorem triangle_equilibrium :
    Sustains (copyCycle (1/2) (by norm_num) (finRotate 3) visits.1) (1/2) 1 (3/4) := by
  apply sustains_copy_cycle (by norm_num) (by norm_num) _ visits (by norm_num)
  norm_num [threshold,Finset.sum_range_succ]

end ProgramEquilibrium.Examples
