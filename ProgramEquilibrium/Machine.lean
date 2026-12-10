module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Fresh calls on a directed network

An invocation has a private natural-number work state. A program can compute, return an action
(`true` means contribute), or issue an allowed call and resume on its answer. Each transition
samples a fresh instruction. Only the interpreter manages the stack and the prefix length.
-/

@[expose] public section
namespace ProgramEquilibrium

variable {n : ℕ}

/-- Allowed directed calls on the labelled player set. -/
abbrev Network (n : ℕ) := Fin n → Fin n → Prop

/-- Private randomized computation can continue for arbitrarily many local steps or calls. -/
inductive Instruction (G : Network n) (i : Fin n) where
  | finish (action : Bool)
  | advance (state : ℕ)
  | call (j : Fin n) (allowed : G i j) (resume : Bool → ℕ)

/-- Each invocation starts in private state zero. A kernel can store finite histories in ℕ. -/
abbrev Program (G : Network n) (i : Fin n) := ℕ → PMF (Instruction G i)

/-- The same installed code serves all invocations of a given player. -/
abbrev Profile (G : Network n) := (i : Fin n) → Program G i

/-- A suspended caller, held by the interpreter. -/
abbrev Frame (n : ℕ) := Fin n × (Bool → ℕ)

/-- An active local computation with its suspended callers, or a completed root. -/
inductive Config (n : ℕ) where
  | running (i : Fin n) (state : ℕ) (stack : List (Frame n))
  | done (action : Bool)

/-- The command at a call site and the root constructor share this entry point. -/
def enter (i : Fin n) (stack : List (Frame n)) : Config n := .running i 0 stack

variable {G : Network n}

/-- Execute one sampled instruction. Callers supply neither the callee's state nor its coins. -/
def dispatch {i : Fin n} (stack : List (Frame n)) : Instruction G i → Config n
  | .finish a => match stack with
    | [] => .done a
    | (caller, resume) :: rest => .running caller (resume a) rest
  | .advance s => .running i s stack
  | .call j _ resume => enter j ((i, resume) :: stack)

/-- A fresh transition of the installed profile, absorbing after a root return. -/
noncomputable def step (P : Profile G) : Config n → PMF (Config n)
  | .done a => PMF.pure (.done a)
  | .running i s stack => (P i s).map (dispatch stack)

/-- A nonempty finite execution prefix, with the current configuration first. -/
structure CallPrefix (n : ℕ) where
  current : Config n
  previous : List (Config n)

/-- Sample a finite history using the given transition kernel. -/
noncomputable def runPrefixes (next : Config n → PMF (Config n)) (start : Config n) :
    ℕ → PMF (CallPrefix n)
  | 0 => PMF.pure ⟨start, []⟩
  | t + 1 => (runPrefixes next start t).bind fun h ↦
    (next h.current).map fun s ↦ ⟨s, h.current :: h.previous⟩

/-- Law of a finite prefix from root i. Binding at every step gives independent fresh draws. -/
noncomputable def prefixes (P : Profile G) (i : Fin n) :=
  runPrefixes (step P) (enter i [])

/-- The eventual mass of a root action, from absorbing finite-prefix events. -/
noncomputable def mass (P : Profile G) (i : Fin n) (a : Bool) : ENNReal :=
  ⨆ t : ℕ, ((prefixes P i t).map CallPrefix.current) (.done a)

/-- All roots return an action almost surely. -/
def Terminates (P : Profile G) : Prop :=
  ∀ i, mass P i false + mass P i true = 1

/-- Unilateral code substitution, including in recursive calls back to the deviator. -/
def replace (P : Profile G) (i : Fin n) (d : Program G i) : Profile G :=
  Function.update P i d

/-- Admission concerns the executions of the replaced profile, with no bound on expected time. -/
def Admissible (P : Profile G) (i : Fin n) (d : Program G i) : Prop :=
  Terminates (replace P i d)

end ProgramEquilibrium
