module

import ProgramEquilibrium.Game

/-!
# Invocation boundary tests

A proposed replacement with access to the caller's stack fails to typecheck. A legal attempt
instead tests the private work state. The two entry equations below test what it will see.
The verification script builds this test module separately from the library import.
-/

namespace ProgramEquilibrium.InterfaceTests

variable {n : ℕ} {G : Network n} {i j : Fin n}

-- This policy would save its cost while returning cooperation to all its observers.
private noncomputable def inspectStack (stack : List (Frame n)) : PMF (Instruction G i) :=
  PMF.pure (.finish (!stack.isEmpty))

-- Installing the proposed policy as a replacement must fail at the input type.
#check_failure (inspectStack : Program G i)

-- A legal alternative uses the only argument the program actually receives.
private noncomputable def guess : Program G i := fun s ↦ PMF.pure (.finish (s != 0))

-- Read the instruction distribution selected by the evaluator before it dispatches the command.
private noncomputable def draw (P : Profile G) (c : Config n) :
    Option ((k : Fin n) × PMF (Instruction G k)) :=
  match c with
  | .running k s _ => some ⟨k, P k s⟩
  | .done _ => none

-- These checks hold for every profile, including one with guess installed.
example (P : Profile G) : draw P (enter j []) = some ⟨j, P j 0⟩ := rfl

example (P : Profile G) (h : G i j) (resume : Bool → ℕ) (stack : List (Frame n)) :
    draw P (dispatch stack (.call j h resume)) = some ⟨j, P j 0⟩ := rfl

example : (guess : Program G i) 0 = PMF.pure (.finish false) := rfl

-- The interpreter can execute divergence, so admissibility is a substantive restriction.
private noncomputable def spin : Program G i := fun s ↦ PMF.pure (.advance s)

-- A single invocation can make two calls, using the first answer to decide the second response.
private noncomputable def twice (h : G i j) : Program G i := fun s ↦ PMF.pure <| match s with
  | 0 => .call j h (fun a ↦ if a then 1 else 2)
  | 1 => .call j h (fun a ↦ if a then 3 else 4)
  | 2 => .call j h (fun _ ↦ 4)
  | k => .finish (k == 3)

end ProgramEquilibrium.InterfaceTests
