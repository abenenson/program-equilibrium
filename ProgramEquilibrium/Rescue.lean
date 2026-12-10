module

public import ProgramEquilibrium.Oracle

/-! # Support of finite contributing traces after an off-path reply -/

@[expose] public section
namespace ProgramEquilibrium
open scoped ENNReal
variable {n : ℕ} {G : Network n}

private theorem avg_mono_on {α : Type*} (μ : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ μ.support, f x ≤ g x) : avg μ f ≤ avg μ g := by
  apply tsum_le_tsum
  intro x
  by_cases hx : μ x = 0
  · simp [hx]
  · exact mul_le_mul_right (h x ((PMF.mem_support_iff _ _).mpr hx)) _

private theorem eq_on_of_avg_eq {α : Type*} (μ : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ x, f x ≤ g x) (he : avg μ f = avg μ g) (hf : avg μ f ≠ ⊤) :
    ∀ x ∈ μ.support, f x = g x := by
  have hid : g = fun x ↦ f x + (g x-f x) :=
    funext fun x ↦ (add_tsub_cancel_of_le (h x)).symm
  have hz : avg μ (fun x ↦ g x-f x) = 0 := by
    apply le_antisymm _ zero_le
    apply (ENNReal.add_le_add_iff_left hf).mp
    rw [add_zero, ← avg_add, ← hid, he]
  intro x hx
  have hh := tsum_eq_zero_iff.mp hz x
  exact (h x).antisymm (tsub_eq_zero_iff_le.mp ((mul_eq_zero.mp hh).resolve_left
    ((PMF.mem_support_iff _ _).mp hx)))

/-- Zero eventual contribution is preserved when the support of each step is narrowed. -/
theorem result_mass_zero_of_support (F S : Profile G)
    (h : ∀ c, (step S c).support ⊆ (step F c).support) (c : Config n)
    (hz : resultMass F c true = 0) : resultMass S c true = 0 := by
  apply le_antisymm _ zero_le
  apply iSup_le
  intro t
  induction t generalizing c with
  | zero =>
    cases c with
    | done b => cases b <;> simp_all [PMF.pure_apply]
    | running => simp [PMF.pure_apply]
  | succ t ih =>
    rw [result_mass_step] at hz
    rw [at_time_first, PMF.bind_apply]
    apply le_trans _ (avg_const (step S c) 0).le
    apply avg_mono_on
    intro z hz'
    exact ih z ((mul_eq_zero.mp (tsum_eq_zero_iff.mp hz z)).resolve_left
      ((PMF.mem_support_iff _ _).mp (h c hz')))

/-- Killing a specified collection of configurations only reduces contribution mass. -/
theorem kill_le (F K : Profile G) (bad : Config n → Prop)
    (trap : ∀ c, bad c → resultMass K c true = 0)
    (same : ∀ c, ¬bad c → step K c = step F c) (c : Config n) :
    resultMass K c true ≤ resultMass F c true := by
  apply iSup_le
  intro t
  induction t generalizing c with
  | zero => exact le_iSup (fun u ↦ atTime F c u (.done true)) 0
  | succ t ih =>
    by_cases hb : bad c
    · exact (le_iSup (fun u ↦ atTime K c u (.done true)) _).trans
        ((trap c hb).le.trans zero_le)
    rw [at_time_first, PMF.bind_apply, result_mass_step F]
    rw [same c hb]
    exact avg_mono _ ih

/-- If allowing the off-path continuation rescues no contribution under a full-support
test, it rescues none under any narrower test. The proof follows finite return traces. -/
theorem no_rescue_of_support (F K S Z : Profile G) (bad : Config n → Prop)
    (trap : ∀ c, bad c → resultMass K c true = 0)
    (same : ∀ c, ¬bad c → step K c = step F c)
    (same' : ∀ c, ¬bad c → step Z c = step S c)
    (hsub : ∀ c, (step S c).support ⊆ (step F c).support)
    (c : Config n) (he : resultMass F c true = resultMass K c true) :
    resultMass S c true ≤ resultMass Z c true := by
  apply iSup_le
  intro t
  induction t generalizing c with
  | zero => exact le_iSup (fun u ↦ atTime Z c u (.done true)) 0
  | succ t ih =>
    by_cases hb : bad c
    · have hz := result_mass_zero_of_support F S hsub c (he.trans (trap c hb))
      exact (le_iSup (fun u ↦ atTime S c u (.done true)) _).trans (hz.le.trans zero_le)
    have hfin : resultMass K c true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ ↦ PMF.coe_le_one ..)
    rw [result_mass_step F, result_mass_step K, same c hb] at he
    rw [result_mass_step K, same c hb] at hfin
    rw [at_time_first, PMF.bind_apply, result_mass_step Z, same' c hb]
    exact avg_mono_on _ fun z hz ↦ ih z
      ((eq_on_of_avg_eq _ (kill_le F K bad trap same) he.symm hfin z (hsub c hz)).symm)

end ProgramEquilibrium
