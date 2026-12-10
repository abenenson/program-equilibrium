module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The geometric cooperation threshold -/

@[expose] public section
namespace ProgramEquilibrium

/-- Off-diagonal exposure on a full-budget spanning cycle. -/
noncomputable def threshold (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1), p ^ (k + 1)

end ProgramEquilibrium
