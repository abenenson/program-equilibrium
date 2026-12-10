module

public import ProgramEquilibrium.Game

/-!
# Program equilibrium statements

These propositions state the equilibrium results for the finite-prefix interpreter.
Deviations range over open-call machines with arbitrary finite private transcripts.
-/

@[expose] public section
namespace ProgramEquilibrium

/-- Every root terminates almost surely exactly when the replacement's own root does. -/
def AdmissibilityStatement : Prop :=
  ∀ {n : ℕ} {G : Network n} (p : ℝ) (_ : 0 < p) (_ : p < 1) (S : Policies G),
    WithinBudget S p → ∀ i (d : Program (OpenCalls n) i),
      let P := replace (install S) i d
      Admissible (install S) i d ↔ mass P i false + mass P i true = 1

/-- Operational reduction for arbitrary deviations, with exact gain for terminating ones. -/
def MarginalReductionStatement : Prop :=
  ∀ {n : ℕ} {G : Network n} (p : ℝ) (_ : 0 < p) (_ : p < 1) (S : Policies G),
    WithinBudget S p → Cooperates (install S) → ∀ (b c : ℝ) (_ : 0 < b) i,
    let D := defect (OpenCalls n) i
    Admissible (install S) i D ∧ ∀ d : Program (OpenCalls n) i,
      let P := replace (install S) i d
      let q := (mass P i false).toReal
      let r := (1 - (mass P i false + mass P i true)).toReal
      gain (install S) b c i d ≤ (q + r) * gain (install S) b c i D ∧
      (Admissible (install S) i d → gain (install S) b c i d = q * gain (install S) b c i D)

/-- Sharp upper bound, exact PMF rigidity at equality and a uniform strict graph-specific gap. -/
def ExtremalStatement : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (G : Network n)
    (p : ℝ) (_ : 0 < p) (hp : p < 1),
    (∀ (b c : ℝ) (_ : 0 < b) (S : Policies G), Sustains S p b c → c / b ≤ threshold n p) ∧
    (∀ (b c : ℝ) (_ : 0 < b) (_ : c / b = threshold n p) (S : Policies G),
      Sustains S p b c ↔ ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle p hp.le σ hσ.1) ∧
    ((¬ ∃ σ, SpanningCycle G σ) → ∃ t : ℝ, t < threshold n p ∧
      ∀ (b c : ℝ) (_ : 0 < b) (S : Policies G), Sustains S p b c → c / b ≤ t)

/-- The headline includes the unrestricted deviation inequality and admissibility equivalence. -/
def CallNetworkStatement : Prop := AdmissibilityStatement ∧ MarginalReductionStatement ∧ ExtremalStatement

end ProgramEquilibrium
