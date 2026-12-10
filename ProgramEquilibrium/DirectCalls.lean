module

public import ProgramEquilibrium.AdaptiveHit

/-! # Occupation counts of calls issued by the root frame -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- Install graph-respecting programs in the interpreter that allows unrestricted replacements. -/
noncomputable def openProfile (P : Profile G) : Profile (OpenCalls n) := fun x s ↦
  (P x s).map fun
    | .finish b => .finish b
    | .advance u => .advance u
    | .call j _ k => .call j trivial k

/-- Weight charged at the issue of a call. -/
def issueWeight {x : Fin n} (w : Fin n → ℝ≥0∞) : Instruction G x → ℝ≥0∞
  | .call j _ _ => w j
  | _ => 0

/-- Only the owner's top-level instructions incur direct-call charges. -/
noncomputable def directReward (P : Profile G) (owner : Fin n) (w : Fin n → ℝ≥0∞) :
    Config n → ℝ≥0∞
  | .running x s [] => if x = owner then avg (P x s) (issueWeight w) else 0
  | _ => 0

/-- Occupation integral of the immediate reward against the interpreter configuration laws. -/
noncomputable def occupation (P : Profile G) (r : Config n → ℝ≥0∞) (c : Config n) : ℝ≥0∞ :=
  ∑' t, avg (atTime P c t) r

/-- Expected number of calls directly issued to j by a fresh invocation of x. -/
noncomputable def directCalls (P : Profile G) (x j : Fin n) : ℝ≥0∞ :=
  occupation P (directReward P x (fun k ↦ if k = j then 1 else 0)) (enter x [])

theorem avg_bind {α β : Type*} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    avg (μ.bind k) f = avg μ (fun x ↦ avg (k x) f) := by
  simp only [avg, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [tsum_comm]

theorem avg_sum {α ι : Type*} (μ : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    avg μ (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, avg μ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, avg_add, ih]

theorem occupation_step (P : Profile G) (r : Config n → ℝ≥0∞) (c : Config n) :
    occupation P r c = r c + avg (step P c) (occupation P r) := by
  unfold occupation
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [at_time_zero, avg_pure, at_time_first, avg_bind]
  congr 1
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]

/-- Finite occupation sums yield the least nonnegative solution of the reward recursion. -/
theorem occupation_le (P : Profile G) (r F : Config n → ℝ≥0∞)
    (h : ∀ c, r c + avg (step P c) F ≤ F c) (c : Config n) : occupation P r c ≤ F c := by
  rw [occupation, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro t
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    simp only [at_time_first, at_time_zero, avg_pure, avg_bind]
    rw [← avg_sum]
    rw [add_comm]
    exact (add_le_add_right (avg_mono (step P c) ih) _).trans (h c)

/-- During a subcall with a suspended parent, every charged instruction occurs after
the subtree returns. Both continuation weights may be infinite. -/
theorem direct_occupation_graft (P : Profile G) (x : Fin n) (w : Fin n → ℝ≥0∞)
    (frame : Frame n) (st : List (Frame n)) (c : Config n) :
    occupation P (directReward P x w) (graft (frame :: st) c) =
      returned P c (fun b ↦ occupation P (directReward P x w)
        (resumeCallers (frame :: st) (.done b))) := by
  let r := directReward P x w
  let K := frame :: st
  let v := fun b ↦ occupation P r (resumeCallers K (.done b))
  have hz (j s inner) : r (graft K (.running j s inner)) = 0 := by
    cases inner <;> rfl
  change occupation P r (graft K c) = returned P c v
  apply le_antisymm
  · rw [occupation, ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro t
    induction t generalizing c with
    | zero => simp
    | succ t ih =>
      cases c with
      | done b =>
        rw [returned_done]
        exact sum_le_tsum _
      | running j s inner =>
        rw [sum_range_succ']
        simp only [at_time_first, avg_bind, at_time_zero, avg_pure, hz, add_zero, step_graft, avg_map]
        rw [returned_step P (.running j s inner)]
        rw [← avg_sum]
        exact avg_mono _ ih
  · apply returned_le P v (fun c ↦ occupation P r (graft K c)) (fun _ ↦ le_rfl)
    intro j s inner
    rw [occupation_step P r (graft K _), hz, zero_add, step_graft, avg_map]

/-- One local instruction charges its call at issue time. On return from that call,
the saved state resumes with the fresh child's actual return law. -/
theorem direct_occupation_step (P : Profile G) (x : Fin n) (s : ℕ) (w : Fin n → ℝ≥0∞) :
    occupation P (directReward P x w) (.running x s []) =
      avg (P x s) (fun cmd ↦ match cmd with
        | .finish _ => 0
        | .advance u => occupation P (directReward P x w) (.running x u [])
        | .call j _ k => w j + returned P (enter j []) (fun b ↦
            occupation P (directReward P x w) (.running x (k b) []))) := by
  rw [occupation_step]
  simp only [directReward, ite_true, step, avg_map, ← avg_add]
  congr 1
  funext cmd
  cases cmd with
  | finish b => simp [issueWeight, dispatch, occupation, directReward]
  | advance u => simp [issueWeight, dispatch]
  | call j hj k =>
    exact congrArg (w j + ·) (direct_occupation_graft P x w (x,k) [] (enter j []))

/-- Finite weighted sums of direct calls are integrals of the corresponding issue weights. -/
theorem occupation_weighted (P : Profile G) (x : Fin n) (w : Fin n → ℝ≥0∞) :
    occupation P (directReward P x w) (enter x []) = ∑ j, directCalls P x j * w j := by
  let r := fun j ↦ directReward P x (fun k ↦ if k = j then 1 else 0)
  have hre (c : Config n) : directReward P x w c = ∑ j, r j c * w j := by
    cases c with
    | done => simp [r, directReward]
    | running y s st =>
      cases st with
      | cons => simp [r, directReward]
      | nil =>
        by_cases hy : y = x
        · subst y
          simp only [directReward, r, ite_true, ← avg_mul_const, ← avg_sum]
          congr 1
          funext cmd
          cases cmd <;> simp [issueWeight, ite_mul]
        · simp [directReward, r, hy]
  simp only [directCalls, occupation, funext hre, avg_sum, avg_mul_const, ← ENNReal.tsum_mul_right]
  rw [show (∑' t, ∑ j, avg (atTime P (enter x []) t) (r j) * w j) =
      ∑' t, ∑' j, avg (atTime P (enter x []) t) (r j) * w j by simp [tsum_fintype], tsum_comm]
  simp [tsum_fintype, r]

/-- An honest invocation never issues a direct call outside its graph. -/
theorem direct_calls_open_profile_zero (P : Profile G) {x j : Fin n} (hj : ¬ G x j) :
    directCalls (openProfile P) x j = 0 := by
  have h : directReward (openProfile P) x (fun k ↦ if k = j then 1 else 0) = fun _ ↦ 0 := by
    funext c
    cases c with
    | done => rfl
    | running y s st =>
      cases st with
      | cons => rfl
      | nil =>
        by_cases h : y = x
        · subst y
          simp only [directReward, ite_true, openProfile, avg_map]
          convert avg_const (P x s) 0 using 2
          funext cmd
          cases cmd with
          | call k hk _ => simp [issueWeight, show k ≠ j from fun e ↦ hj (e ▸ hk)]
          | _ => rfl
        · simp [directReward, h]
  simp [directCalls, occupation, h]

end ProgramEquilibrium
