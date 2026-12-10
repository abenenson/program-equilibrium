module

public import ProgramEquilibrium.EntryDomination

/-! # The first direct call of an adaptive invocation -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- Pay a reward at the first call issued, following private advances up to the horizon.
Finishing or exhausting the horizon before issuing a call pays zero. -/
noncomputable def firstCallBy (P : Profile G) (x : Fin n)
    (w : Fin n → (Bool → ℕ) → ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 0
  | t+1, s => avg (P x s) fun cmd ↦ match cmd with
    | .finish _ => 0
    | .advance u => firstCallBy P x w t u
    | .call j _ k => w j k

/-- Expected reward at the first direct call, zero if a fresh root never calls. -/
noncomputable def firstCall (P : Profile G) (x : Fin n) (w : Fin n → (Bool → ℕ) → ℝ≥0∞) :=
  ⨆ t, firstCallBy P x w t 0

private theorem firstCallBy_mono (P : Profile G) (x : Fin n) (w) (s) :
    Monotone fun t ↦ firstCallBy P x w t s := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing s with
  | zero => exact zero_le
  | succ t ih =>
    apply avg_mono
    intro cmd
    cases cmd with
    | advance u => exact ih u
    | _ => rfl

theorem first_call_add (P : Profile G) (x : Fin n) (w v) :
    firstCall P x (fun j k ↦ w j k + v j k) = firstCall P x w + firstCall P x v := by
  unfold firstCall
  rw [ENNReal.iSup_add_iSup_of_monotone (firstCallBy_mono ..) (firstCallBy_mono ..)]
  congr 1
  funext t
  suffices ∀ s, firstCallBy P x (fun j k ↦ w j k + v j k) t s =
      firstCallBy P x w t s + firstCallBy P x v t s from this 0
  induction t with
  | zero => simp [firstCallBy]
  | succ t ih =>
    intro s
    simp only [firstCallBy, ← avg_add]
    congr 1
    funext cmd
    cases cmd <;> simp [ih]

/-- A root cannot enter another player before issuing its first call. -/
theorem entry_le_first_call (P : Profile G) {x i : Fin n} (hx : x ≠ i) :
    rootEntry P x i ≤ firstCall P x (fun _ _ ↦ 1) := by
  apply iSup_le
  intro t
  apply le_trans _ (le_iSup (fun u ↦ firstCallBy P x (fun _ _ ↦ 1) u 0) t)
  suffices ∀ s, entryBy P i t (.running x s []) ≤ firstCallBy P x (fun _ _ ↦ 1) t s from this 0
  induction t with
  | zero => exact fun _ ↦ le_rfl
  | succ t ih =>
    intro s
    simp only [entryBy, entryStep, ite_eq_right hx, step, avg_map, firstCallBy]
    apply avg_mono
    intro cmd
    cases cmd with
    | finish b => cases t <;> exact le_rfl
    | advance u => exact ih u
    | call j hj k => exact entry_by_le_one P i t _

/-- Expected direct-call charge after the first call. The parent accrues further charges
only after its first child returns, according to that child's actual reply law. -/
noncomputable def laterCalls (P : Profile G) (x : Fin n) (w : Fin n → ℝ≥0∞) :=
  firstCall P x fun j k ↦ returned P (enter j []) fun b ↦
    occupation P (directReward P x w) (.running x (k b) [])

/-- The first issue and the calls issued after it are charged to the total occupation. -/
theorem first_call_add_later_le (P : Profile G) (x : Fin n) (w : Fin n → ℝ≥0∞) :
    firstCall P x (fun j _ ↦ w j) + laterCalls P x w ≤ ∑ j, directCalls P x j * w j := by
  rw [laterCalls, ← first_call_add, ← occupation_weighted]
  apply iSup_le
  intro t
  let cost := fun s ↦ occupation P (directReward P x w) (.running x s [])
  let charge := fun j (k : Bool → ℕ) ↦ w j + returned P (enter j []) (fun b ↦ cost (k b))
  suffices ∀ s, firstCallBy P x charge t s ≤ cost s from this 0
  induction t with
  | zero => exact fun _ ↦ zero_le
  | succ t ih =>
    intro s
    rw [show cost s = _ from direct_occupation_step P x s w]
    apply avg_mono
    intro cmd
    cases cmd with
    | advance u => exact ih u
    | _ => exact le_rfl

theorem first_call_mono (P : Profile G) (x : Fin n) {w v : Fin n → (Bool → ℕ) → ℝ≥0∞}
    (hv : ∀ j k, w j k ≤ v j k) : firstCall P x w ≤ firstCall P x v := by
  apply iSup_mono
  intro t
  suffices ∀ s, firstCallBy P x w t s ≤ firstCallBy P x v t s from this 0
  induction t with
  | zero => exact fun _ ↦ le_rfl
  | succ t ih =>
    intro s
    apply avg_mono
    intro cmd
    cases cmd with
    | finish => rfl
    | advance u => exact ih u
    | call j _ k => exact hv j k

/-- Probability of issuing another top-level call starting in a specified private state. -/
noncomputable def callProbFrom (P : Profile G) (x : Fin n) (s : ℕ) :=
  ⨆ t, firstCallBy P x (fun _ _ ↦ 1) t s

private theorem callProbFrom_le_one (P : Profile G) (x : Fin n) (s : ℕ) :
    callProbFrom P x s ≤ 1 := by
  apply iSup_le
  intro t
  induction t generalizing s with
  | zero => exact zero_le
  | succ t ih =>
    apply le_trans _ (avg_const (P x s) 1).le
    apply avg_mono
    intro cmd
    cases cmd with
    | finish => exact zero_le
    | advance u => exact ih u
    | call => rfl

private theorem callProbFrom_le_count (P : Profile G) (x : Fin n) (s : ℕ) :
    callProbFrom P x s ≤ occupation P (directReward P x (fun _ ↦ 1)) (.running x s []) := by
  apply iSup_le
  intro t
  induction t generalizing s with
  | zero => exact zero_le
  | succ t ih =>
    rw [direct_occupation_step]
    apply avg_mono
    intro cmd
    cases cmd with
    | finish => rfl
    | advance u => exact ih u
    | call => exact le_self_add

/-- Probability of issuing exactly one direct call, to i. From the first call subtract the
probability that its child returns and the resumed parent issues another call. -/
noncomputable def singleCall (P : Profile G) (x i : Fin n) :=
  firstCall P x fun j k ↦ if j = i then
    1 - returned P (enter j []) (fun b ↦ callProbFrom P x (k b)) else 0

theorem single_call_of_later_zero (P : Profile G) (x i : Fin n)
    (hz : laterCalls P x (fun _ ↦ 1) = 0) :
    singleCall P x i = firstCall P x (fun j _ ↦ if j = i then 1 else 0) := by
  let next := fun j (k : Bool → ℕ) ↦ returned P (enter j []) (fun b ↦ callProbFrom P x (k b))
  have hn j k : next j k ≤ 1 :=
    returned_le P _ (fun _ ↦ 1) (fun _ ↦ callProbFrom_le_one ..)
      (fun _ _ _ ↦ (avg_const ..).le) (enter j [])
  let second := fun j k ↦ if j = i then next j k else 0
  have hzero : firstCall P x second = 0 := by
    apply le_antisymm _ zero_le
    rw [← hz]
    apply first_call_mono
    intro j k
    by_cases hj : j = i
    · simp only [second, hj, ite_true, next, returned]
      exact add_le_add (mul_le_mul_right (callProbFrom_le_count ..) _)
        (mul_le_mul_right (callProbFrom_le_count ..) _)
    · simp [second, hj]
  calc singleCall P x i = singleCall P x i + firstCall P x second := by rw [hzero, add_zero]
       _ = _ := ?_
  rw [singleCall, ← first_call_add]
  congr 1
  funext j k
  by_cases hj : j = i
  · simp only [hj, ite_true, second, ← show ∀ j k, next j k =
        returned P (enter j []) (fun b ↦ callProbFrom P x (k b)) from fun _ _ ↦ rfl,
      tsub_add_cancel_of_le (hn _ _)]
  · simp [second, hj]

end ProgramEquilibrium
