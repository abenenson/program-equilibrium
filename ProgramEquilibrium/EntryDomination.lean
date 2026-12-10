module

public import ProgramEquilibrium.DirectCalls
public import ProgramEquilibrium.Exposure

/-! # Adaptive first-entry probabilities are dominated by direct-call routing -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- Probability of entering i from a fresh root x. -/
noncomputable abbrev rootEntry (P : Profile G) (x i : Fin n) := entryProb P i (enter x [])

/-- At a non-target root, the union bound over issued calls uses the expected number
of each type of child. The child may be chosen adaptively after previous answers. -/
theorem entry_le_direct_calls (P : Profile G) {x i : Fin n} (hx : x ≠ i) :
    rootEntry P x i ≤ ∑ j, directCalls P x j * rootEntry P j i := by
  let w := fun j ↦ rootEntry P j i
  let r := directReward P x w
  rw [← occupation_weighted]
  apply iSup_le
  intro t
  suffices ∀ s, entryBy P i t (.running x s []) ≤ occupation P r (.running x s []) from this 0
  induction t with
  | zero => exact fun _ ↦ zero_le
  | succ t ih =>
    intro s
    rw [show occupation P r (.running x s []) = _ from direct_occupation_step P x s w]
    simp only [entryBy, entryStep, ite_eq_right hx, step, avg_map]
    apply avg_mono
    intro cmd
    cases cmd with
    | finish b =>
      cases t <;> rfl
    | advance u => exact ih u
    | call j hj k =>
      exact entry_by_graft_le P i [(x,k)] (fun b ↦ occupation P r (.running x (k b) []))
        t (fun b ↦ ih (k b)) (enter j [])

/-- Uniform budget on direct calls per fresh root invocation in all-honest play. -/
def ExpectedBudget (P : Profile G) (p : ℝ) : Prop :=
  ∀ x, ∑ j, directCalls P x j ≤ ENNReal.ofReal p

theorem ExpectedBudget.finite {P : Profile G} {p : ℝ} (h : ExpectedBudget P p) (x j) :
    directCalls P x j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((single_le_sum (fun k _ ↦ zero_le (a := directCalls P x k)) (mem_univ j)).trans (h x))

/-- Real-valued direct-call matrix of an adaptive profile under the expected budget. -/
noncomputable def expectedRouting (P : Profile G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) : Routing (Fin n) p where
  weight x j := (directCalls P x j).toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  row_le x := by
    rw [← ENNReal.toReal_sum fun j _ ↦ h.finite x j]
    simpa [hp.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x)
  positive := hp
  lt_one := hp'

/-- A subsolution of the discounted hit equations lies below their unique solution. -/
theorem Routing.subsolution_le {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (Q : Routing V p) (i : V) (f : V → ℝ) (hi : f i ≤ 1)
    (h : ∀ x, x ≠ i → f x ≤ ∑ j, Q.weight x j * f j) (x : V) : f x ≤ Q.firstHit x i := by
  have : Nonempty V := ⟨x⟩
  let d := fun y ↦ f y - Q.firstHit y i
  obtain ⟨z, hz⟩ := Finite.exists_max d
  by_contra! hx
  have hd : 0 < d z := (sub_pos.mpr hx).trans_le (hz x)
  have hzi : z ≠ i := by
    rintro rfl
    simp [d, not_lt_of_ge hi] at hd
  have hstep := h z hzi
  have hbound := Q.weighted_le z hd.le hz
  simp only [d, mul_sub, sum_sub_distrib, ← Q.first_hit_of_ne hzi] at hbound
  exact (mul_lt_of_lt_one_left hd Q.lt_one).not_ge (by dsimp [d]; linarith)

/-- First-entry domination for arbitrary machines, with no restrictions on private
state, branching or termination beyond the expected direct-call budget. -/
theorem entry_le_first_hit (P : Profile G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (x i : Fin n) :
    (rootEntry P x i).toReal ≤ (expectedRouting P hp hp' h).firstHit x i := by
  apply Routing.subsolution_le _ i (fun y ↦ (rootEntry P y i).toReal)
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (entry_prob_le_one P i _)
  · intro y hy
    have he (j) : rootEntry P j i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (entry_prob_le_one P i _)
    have hm (j) : directCalls P y j * rootEntry P j i ≠ ⊤ :=
      ENNReal.mul_ne_top (h.finite y j) (he j)
    have hb := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ hm j) (entry_le_direct_calls P hy)
    simpa only [ENNReal.toReal_sum fun j _ ↦ hm j, ENNReal.toReal_mul, expectedRouting] using hb

end ProgramEquilibrium
