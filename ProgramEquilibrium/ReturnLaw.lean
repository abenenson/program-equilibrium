module

public import ProgramEquilibrium.Machine

/-!
# First return under suspended callers

The observer intercepts a finish instruction precisely when it would return from the marked
invocation. All internal calls, local computation, and draws use the installed profile.
-/

@[expose] public section
namespace ProgramEquilibrium

variable {n : ℕ} {G : Network n}

/-- Observe the returned bit just before the interpreter hands it to the marked caller. -/
def observeDispatch {i : Fin n} (depth : ℕ) (stack : List (Frame n)) :
    Instruction G i → Config n
  | .finish a => if stack.length = depth then .done a else dispatch (G := G) (i := i) stack (.finish a)
  | cmd => dispatch stack cmd

/-- Absorbing kernel for the first return from the marked invocation. -/
noncomputable def observedStep (P : Profile G) (depth : ℕ) : Config n → PMF (Config n)
  | .done a => PMF.pure (.done a)
  | .running i s stack => (P i s).map (observeDispatch depth stack)

/-- Append suspended caller frames below the currently executing invocation. -/
def withCallers (outer : List (Frame n)) : Config n → Config n
  | .running i s inner => .running i s (inner ++ outer)
  | .done a => .done a

/-- Feed the observed answer to the actual caller. Active configurations continue as usual. -/
def resumeCallers (outer : List (Frame n)) : Config n → Config n
  | .done a => match outer with
    | [] => .done a
    | (caller, resume) :: rest => .running caller (resume a) rest
  | c => c

/-- Until the marked return, dropping the observer and delivering its answer reproduces exactly
one ordinary machine step, including the saved caller's possibly non-injective continuation. -/
theorem resume_observed_step (P : Profile G) (outer inner : List (Frame n)) (i : Fin n) (s : ℕ) :
    (observedStep P outer.length (.running i s (inner ++ outer))).map (resumeCallers outer) =
      step P (.running i s (inner ++ outer)) := by
  simp only [observedStep, step, PMF.map_comp]
  congr 1
  funext cmd
  have hlen (a b : ℕ) : a + (b + 1) ≠ b := by omega
  cases cmd <;> cases inner <;> cases outer <;>
    simp [observeDispatch, dispatch, resumeCallers, enter, hlen]

/-- Coupled steps use the identical sampled command in the standalone and suspended executions. -/
theorem observed_step_with_callers (P : Profile G) (outer : List (Frame n)) (c : Config n) :
    observedStep P outer.length (withCallers outer c) = (step P c).map (withCallers outer) := by
  cases c with
  | done a => simp [withCallers, observedStep, step, PMF.pure_map]
  | running i s inner =>
    simp only [withCallers, observedStep, step, PMF.map_comp]
    congr 1
    funext cmd
    cases cmd <;> cases inner <;>
      simp [observeDispatch, dispatch, withCallers, enter]
    omega

/-- Apply a configuration transformation at every time in a finite history. -/
def CallPrefix.mapConfigs (f : Config n → Config n) (h : CallPrefix n) : CallPrefix n :=
  ⟨f h.current, h.previous.map f⟩

/-- A coupling of one-step kernels lifts to the full joint law of every finite prefix. -/
theorem map_run_prefixes (A B : Config n → PMF (Config n)) (f : Config n → Config n)
    (hstep : ∀ c, B (f c) = (A c).map f) (start : Config n) (t : ℕ) :
    runPrefixes B (f start) t = (runPrefixes A start t).map (CallPrefix.mapConfigs f) := by
  induction t with
  | zero => simp [runPrefixes, PMF.pure_map, CallPrefix.mapConfigs]
  | succ t ih =>
    simp only [runPrefixes, ih, PMF.bind_map, PMF.map_bind, Function.comp_def,
      CallPrefix.mapConfigs, hstep, PMF.map_comp, List.map_cons]

/-- Start the marked invocation on the actual suspended stack and run to its first return. -/
noncomputable def subcallPrefixes (P : Profile G) (i : Fin n) (outer : List (Frame n)) :=
  runPrefixes (observedStep P outer.length) (enter i outer)

/-- The entire stopped nested trace is a pushforward of the standalone trace for every horizon. -/
theorem subcall_prefixes_eq_map (P : Profile G) (i : Fin n) (outer : List (Frame n)) (t : ℕ) :
    subcallPrefixes P i outer t = (prefixes P i t).map (CallPrefix.mapConfigs (withCallers outer)) :=
  map_run_prefixes _ _ _ (observed_step_with_callers P outer) (enter i []) t

/-- Both invocations have the same returned-action masses at every finite horizon. -/
theorem subcall_return_by (P : Profile G) (i : Fin n) (outer : List (Frame n)) (a : Bool) (t : ℕ) :
    ((subcallPrefixes P i outer t).map CallPrefix.current) (.done a) =
      ((prefixes P i t).map CallPrefix.current) (.done a) := by
  classical
  rw [subcall_prefixes_eq_map, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  rintro ⟨c, previous⟩
  cases c <;> simp [CallPrefix.mapConfigs, withCallers]

/-- Mass returned to the suspended caller, allowing missing mass for divergence. -/
noncomputable def subcallMass (P : Profile G) (i : Fin n) (outer : List (Frame n)) (a : Bool) :
    ENNReal := ⨆ t : ℕ, ((subcallPrefixes P i outer t).map CallPrefix.current) (.done a)

/-- A fresh subcall has exactly its standalone eventual return law, for every installed profile,
including recursively reentrant replacements with positive probability of divergence. -/
theorem subcall_mass_eq_mass (P : Profile G) (i : Fin n) (outer : List (Frame n)) (a : Bool) :
    subcallMass P i outer a = mass P i a := by
  simp only [subcallMass, mass, subcall_return_by]

end ProgramEquilibrium
