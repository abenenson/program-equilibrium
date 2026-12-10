module

public import ProgramEquilibrium.Quorum

/-! # Comparing replacements by their two return masses -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- Finite-horizon composition bound. Any contributing execution must first return from
the marked child, leaving at most the same horizon for the suspended continuation. -/
theorem at_time_graft_le (P : Profile G) (outer : List (Frame n)) (t : ℕ) (a : Bool)
    (v : Bool → ℝ≥0∞) (hv : ∀ b, atTime P (resumeCallers outer (.done b)) t (.done a) ≤ v b)
    (c : Config n) : atTime P (graft outer c) t (.done a) ≤
      atTime P c t (.done false) * v false + atTime P c t (.done true) * v true := by
  induction t generalizing c with
  | zero =>
    cases c with
    | done b => cases b <;> simpa [graft, withCallers, PMF.pure_apply] using hv _
    | running => simp [graft, withCallers, resumeCallers, PMF.pure_apply]
  | succ t ih =>
    cases c with
    | done b => cases b <;> simpa [graft, withCallers, PMF.pure_apply] using hv _
    | running j s st =>
      have hprev (b) := (at_time_mono P a _ (Nat.le_succ t)).trans (hv b)
      simp only [at_time_first, PMF.bind_apply]
      change avg _ _ ≤ avg _ _ * _ + avg _ _ * _
      rw [step_graft, avg_map, ← avg_mul_const, ← avg_mul_const, ← avg_add]
      exact avg_mono _ (ih hprev)

/-- Outside the substituted program, both eventual action masses are monotone in its
two root return masses. Both programs may call back into any part of the profile. -/
theorem mass_le_of_oracle_le (P R : Profile G) (i : Fin n) (same : ∀ x, x ≠ i → P x = R x)
    (hor : ∀ a, mass P i a ≤ mass R i a) (x : Fin n) (a : Bool) :
    mass P x a ≤ mass R x a := by
  apply iSup_le
  intro t
  suffices ∀ x s, (x = i → s = 0) → ∀ a, atTime P (.running x s []) t (.done a) ≤
      resultMass R (.running x s []) a from this x 0 (fun _ ↦ rfl) a
  induction t with
  | zero => intro x s _ a; simp [PMF.pure_apply]
  | succ t ih =>
    intro x s hs a
    by_cases hx : x = i
    · subst x
      rw [hs rfl]
      exact (le_iSup (fun u ↦ atTime P (enter i []) u (.done a)) (t+1)).trans (hor a)
    rw [at_time_first, result_mass_step]
    simp only [PMF.bind_apply]
    change avg (step P _) _ ≤ avg (step R _) _
    simp only [step, avg_map, same x hx]
    apply avg_mono
    intro cmd
    cases cmd with
    | finish b => simp [dispatch, PMF.pure_apply]
    | advance u => exact ih x u (fun h ↦ (hx h).elim) a
    | call j hj k =>
      let K : List (Frame n) := [(x,k)]
      change atTime P (graft K (enter j [])) t (.done a) ≤ resultMass R (graft K (enter j [])) a
      rw [result_mass_graft]
      apply (at_time_graft_le P K t a (fun b ↦ resultMass R (.running x (k b) []) a)
        (fun b ↦ ih x (k b) (fun h ↦ (hx h).elim) a) _).trans
      exact add_le_add (mul_le_mul_left (ih j 0 (fun _ ↦ rfl) false) _)
        (mul_le_mul_left (ih j 0 (fun _ ↦ rfl) true) _)

/-- Equal root return laws give equal action masses throughout the surrounding profile. -/
theorem oracle_substitution (P R : Profile G) (i : Fin n) (same : ∀ x, x ≠ i → P x = R x)
    (hor : ∀ a, mass P i a = mass R i a) (x : Fin n) (a : Bool) : mass P x a = mass R x a :=
  (mass_le_of_oracle_le P R i same (fun b ↦ (hor b).le) x a).antisymm
    (mass_le_of_oracle_le R P i (fun j hj ↦ (same j hj).symm) (fun b ↦ (hor b).ge) x a)

end ProgramEquilibrium
