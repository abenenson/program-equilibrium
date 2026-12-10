module

public import ProgramEquilibrium.ReturnLaw

/-!
# Sequential composition of return probabilities

The eventual masses from an arbitrary configuration solve the first-step equations.
A suspended caller consumes the actual return action and can then run for arbitrary time.
-/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal

variable {α β : Type*}

/-- Expected nonnegative extended-real reward under a discrete draw. -/
noncomputable def avg (μ : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, μ x * f x

theorem avg_mono (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    avg μ f ≤ avg μ g := tsum_le_tsum fun x ↦ by gcongr; exact h x

@[simp] theorem avg_pure (x : α) (f : α → ℝ≥0∞) : avg (PMF.pure x) f = f x := by
  classical
  simp [avg, PMF.pure_apply, ite_mul]

@[simp] theorem avg_const (μ : PMF α) (c : ℝ≥0∞) : avg μ (fun _ ↦ c) = c := by
  simp [avg, ENNReal.tsum_mul_right, μ.tsum_coe]

theorem avg_add (μ : PMF α) (f g : α → ℝ≥0∞) :
    avg μ (fun x ↦ f x + g x) = avg μ f + avg μ g := by
  simp [avg, mul_add, tsum_add]

theorem avg_mul_const (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    avg μ (fun x ↦ f x * c) = avg μ f * c := by
  simp [avg, ← mul_assoc, ENNReal.tsum_mul_right]

theorem avg_map (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    avg (μ.map g) f = avg μ (fun x ↦ f (g x)) := by
  classical
  simp only [avg, PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp [ite_mul]

theorem avg_i_sup (μ : PMF α) (f : ℕ → α → ℝ≥0∞) (h : ∀ x, Monotone fun t ↦ f t x) :
    avg μ (fun x ↦ ⨆ t, f t x) = ⨆ t, avg μ (f t) := by
  simp only [avg, ENNReal.mul_iSup, tsum_eq_iSup_sum]
  rw [iSup_comm (ι := ℕ)]
  congr 1
  funext s
  exact ENNReal.finsetSum_iSup_of_monotone fun x _ _ ht ↦ by gcongr; exact h x ht

variable {n : ℕ} {G : Network n}

/-- Distribution of the configuration at a finite horizon of an execution. -/
noncomputable def atTime (P : Profile G) (c : Config n) (t : ℕ) :=
  (runPrefixes (step P) c t).map CallPrefix.current

@[simp] theorem at_time_zero (P : Profile G) (c : Config n) : atTime P c 0 = PMF.pure c := by
  simp [atTime, runPrefixes, PMF.pure_map]

theorem at_time_last (P : Profile G) (c : Config n) (t : ℕ) :
    atTime P c (t+1) = (atTime P c t).bind (step P) := by
  simp only [atTime, runPrefixes, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  congr 1
  funext h
  exact PMF.map_id _

theorem at_time_first (P : Profile G) (c : Config n) (t : ℕ) :
    atTime P c (t+1) = (step P c).bind (fun s ↦ atTime P s t) := by
  induction t generalizing c with
  | zero => simp [at_time_last, PMF.pure_bind, PMF.bind_pure]
  | succ t ih => rw [at_time_last, ih, PMF.bind_bind]; simp only [at_time_last]

@[simp] theorem at_time_done (P : Profile G) (b : Bool) (t : ℕ) :
    atTime P (.done b) t = PMF.pure (.done b) := by
  induction t with
  | zero => exact at_time_zero _ _
  | succ t ih => simp [at_time_last, ih, PMF.pure_bind, step]

theorem at_time_mono (P : Profile G) (a : Bool) (c : Config n) :
    Monotone fun t ↦ atTime P c t (.done a) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing c with
  | zero =>
    cases c with
    | done b => simp
    | running i s stack => simp [PMF.pure_apply]
  | succ t ih =>
    simp only [at_time_first P c, PMF.bind_apply]
    exact avg_mono (step P c) (fun s ↦ ih s)

/-- Eventual probability of a particular root output from any initial configuration. -/
noncomputable def resultMass (P : Profile G) (c : Config n) (a : Bool) : ℝ≥0∞ :=
  ⨆ t, atTime P c t (.done a)

theorem result_mass_enter (P : Profile G) (i : Fin n) (a : Bool) :
    resultMass P (enter i []) a = mass P i a := rfl

@[simp] theorem result_mass_done (P : Profile G) (a b : Bool) :
    resultMass P (.done b) a = if a = b then 1 else 0 := by
  simp [resultMass, PMF.pure_apply]

theorem result_mass_step (P : Profile G) (c : Config n) (a : Bool) :
    resultMass P c a = avg (step P c) (fun s ↦ resultMass P s a) := by
  simp only [resultMass, avg_i_sup _ _ (at_time_mono P a)]
  rw [← (at_time_mono P a c).iSup_nat_add 1]
  simp only [at_time_first, PMF.bind_apply, avg]

/-- Expected continuation reward, with zero reward on runs that never return. -/
noncomputable def returned (P : Profile G) (c : Config n) (w : Bool → ℝ≥0∞) :=
  resultMass P c false * w false + resultMass P c true * w true

@[simp] theorem returned_done (P : Profile G) (b : Bool) (w : Bool → ℝ≥0∞) :
    returned P (.done b) w = w b := by cases b <;> simp [returned]

theorem returned_step (P : Profile G) (c : Config n) (w : Bool → ℝ≥0∞) :
    returned P c w = avg (step P c) (fun s ↦ returned P s w) := by
  simp only [returned, avg_add, avg_mul_const, ← result_mass_step]

/-- Least nonnegative majorant of the boundary reward closed under taking one more step. -/
theorem returned_le (P : Profile G) (w : Bool → ℝ≥0∞) (F : Config n → ℝ≥0∞)
    (hret : ∀ b, w b ≤ F (.done b))
    (hrun : ∀ i s st, avg (step P (.running i s st)) F ≤ F (.running i s st)) (c : Config n) :
    returned P c w ≤ F c := by
  unfold returned resultMass
  simp only [ENNReal.iSup_mul]
  rw [ENNReal.iSup_add_iSup_of_monotone]
  · apply iSup_le
    intro t
    induction t generalizing c with
    | zero =>
      cases c with
      | done b => cases b <;> simpa [PMF.pure_apply] using hret _
      | running i s st => simp [PMF.pure_apply]
    | succ t ih =>
      cases c with
      | done b => cases b <;> simpa [PMF.pure_apply] using hret _
      | running i s st =>
        simp only [at_time_first P (.running i s st), PMF.bind_apply]
        change avg _ _ * _ + avg _ _ * _ ≤ _
        rw [← avg_mul_const, ← avg_mul_const, ← avg_add]
        exact (avg_mono _ ih).trans (hrun _ _ _)
  all_goals exact fun _ _ ht ↦ mul_le_mul_left (at_time_mono P _ c ht) _

theorem mass_add_le_one (P : Profile G) (i : Fin n) :
    mass P i false + mass P i true ≤ 1 := by
  simpa [returned, result_mass_enter] using returned_le P (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ le_rfl) (fun _ _ _ ↦ (avg_const _ _).le) (enter i [])

/-- Embed a standalone computation and deliver its eventual answer to the saved caller. -/
def graft (outer : List (Frame n)) (c : Config n) := resumeCallers outer (withCallers outer c)

theorem step_graft (P : Profile G) (outer inner : List (Frame n)) (i : Fin n) (s : ℕ) :
    step P (graft outer (.running i s inner)) =
      (step P (.running i s inner)).map (graft outer) := by
  have h := observed_step_with_callers P outer (.running i s inner)
  change step P (.running i s (inner ++ outer)) = _
  rw [← resume_observed_step]
  exact (congrArg (PMF.map (resumeCallers outer)) h).trans (PMF.map_comp _ _ _)

/-- Sequential composition at the first return of a subcall. Either bit can be consumed by
an arbitrary continuation. Divergent subcalls contribute no mass to the outer return. -/
theorem result_mass_graft (P : Profile G) (outer : List (Frame n)) (a : Bool) (c : Config n) :
    resultMass P (graft outer c) a =
      returned P c (fun b ↦ resultMass P (resumeCallers outer (.done b)) a) := by
  let w := fun b ↦ resultMass P (resumeCallers outer (.done b)) a
  change _ = returned P c w
  apply le_antisymm
  · apply iSup_le
    intro t
    induction t generalizing c with
    | zero =>
      cases c with
      | done b =>
        rw [returned_done]
        exact le_iSup (fun t ↦ atTime P (graft outer (.done b)) t (.done a)) 0
      | running i s st => simp [graft, withCallers, resumeCallers, PMF.pure_apply]
    | succ t ih =>
      cases c with
      | done b =>
        rw [returned_done]
        exact le_iSup (fun t ↦ atTime P (graft outer (.done b)) t (.done a)) (t+1)
      | running i s st =>
        rw [at_time_first, PMF.bind_apply]
        change avg _ _ ≤ _
        rw [step_graft, avg_map, returned_step P (.running i s st)]
        exact avg_mono _ ih
  · apply returned_le P w (fun c ↦ resultMass P (graft outer c) a) (fun _ ↦ le_rfl)
    intro i s st
    rw [result_mass_step P (graft outer _), step_graft, avg_map]

end ProgramEquilibrium
