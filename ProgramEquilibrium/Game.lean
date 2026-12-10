module

public import ProgramEquilibrium.Threshold

public import ProgramEquilibrium.Machine

/-!
# One-call policies and public-good program equilibrium

An honest invocation draws a contingent plan, possibly correlating its routing and response.
A unilateral replacement uses the general machine. Expected utility is additive in the
marginals of independent root runs.
-/

@[expose] public section
namespace ProgramEquilibrium

variable {n : ℕ} {G : Network n}

/-- A pure local plan, including the response for either answer to its single call. -/
inductive Plan (G : Network n) (i : Fin n) where
  | stop (a : Bool)
  | ask (j : Fin n) (allowed : G i j) (reply : Bool → Bool)

/-- A randomized one-call plan at each vertex. -/
abbrev Policies (G : Network n) := (i : Fin n) → PMF (Plan G i)

/-- Destination of the plan's call, if it makes one. -/
def Plan.neighbor {i : Fin n} : Plan G i → Option (Fin n)
  | .stop _ => none
  | .ask k _ _ => some k

/-- Outgoing call probabilities before observing a reply. -/
noncomputable def route (S : Policies G) (i j : Fin n) : ENNReal :=
  ((S i).map Plan.neighbor) (some j)

/-- Every invocation spends at most p probability on starting a simulation. -/
def WithinBudget (S : Policies G) (p : ℝ) : Prop :=
  ∀ i, ∑ j, route S i j ≤ ENNReal.ofReal p

/-- Installed machines may query any vertex. Only honest plans carry graph restrictions. -/
abbrev OpenCalls (n : ℕ) : Network n := fun _ _ ↦ True

/-- Compile a plan draw at entry. States 1 and 2 return the saved response after a call. -/
noncomputable def install (S : Policies G) : Profile (OpenCalls n) := fun i s ↦
  if s = 0 then (S i).map fun
    | .stop a => .finish a
    | .ask j _ reply => .call j trivial (fun a ↦ if reply a then 1 else 2)
  else PMF.pure (.finish (decide (s = 1)))

/-- Full contribution almost surely from each root. -/
def Cooperates (P : Profile G) : Prop := ∀ i, mass P i true = 1

/-- Only an eventual contribution pays a cost or supplies benefits. Divergence contributes zero. -/
noncomputable def payoff (P : Profile G) (b c : ℝ) (i : Fin n) : ℝ :=
  b * (∑ j ∈ Finset.univ.erase i, (mass P j true).toReal) - c * (mass P i true).toReal

/-- Program Nash equilibrium against every replacement, including those that may diverge. -/
def Nash (P : Profile G) (b c : ℝ) : Prop :=
  Terminates P ∧ ∀ i (d : Program G i),
    payoff (replace P i d) b c i ≤ payoff P b c i

/-- Feasibility for a specific honest profile. -/
def Sustains (S : Policies G) (p : ℝ) (b c : ℝ) : Prop :=
  WithinBudget S p ∧ Cooperates (install S) ∧ Nash (install S) b c

/-- A spanning successor permutation with allowed arcs and a single orbit. -/
def SpanningCycle (G : Network n) (succ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, G i (succ i)) ∧ ∀ i j, ∃ d : ℕ, succ^[d] i = j

/-- Stop and contribute with the complementary mass, otherwise call the successor and copy. -/
noncomputable def copyCycle (p : ℝ) (hp : p ≤ 1) (σ : Equiv.Perm (Fin n))
    (allowed : ∀ i, G i (σ i)) : Policies G := fun i ↦
  let w := ENNReal.ofReal (p : ℝ)
  let coin := PMF.ofFintype (fun b : Bool ↦ if b then w else 1 - w) (by
    have hw : w ≤ 1 := ENNReal.ofReal_le_one.mpr (by exact_mod_cast hp)
    simp [add_tsub_cancel_of_le hw])
  coin.map fun b ↦ if b then .ask (σ i) (allowed i) id else .stop true

/-- A terminating instruction that ignores its private work state. -/
noncomputable def defect (G : Network n) (i : Fin n) : Program G i :=
  fun _ ↦ PMF.pure (.finish false)

/-- Change in the deviator's own expected payoff. -/
noncomputable def gain (P : Profile G) (b c : ℝ) (i : Fin n) (d : Program G i) : ℝ :=
  payoff (replace P i d) b c i - payoff P b c i

end ProgramEquilibrium
