module

public import ProgramEquilibrium.DeviationGain
public import ProgramEquilibrium.Statements

/-! # Program equilibrium results for the finite-prefix machine -/

@[expose] public section
namespace ProgramEquilibrium

/-- Admissibility of arbitrary open-call replacements is decided by their own root. -/
theorem admissibility : AdmissibilityStatement :=
  fun _p hp hp' S hs i d ↦ admissible_iff_root S hp hp' hs i d

/-- Constant defection controls the gain from any open-call replacement, and gives the
exact gain per unit defection probability for every almost-surely terminating replacement. -/
theorem marginal_reduction : MarginalReductionStatement := by
  intro n G p hp hp' S hs hc b c hb i
  dsimp only
  constructor
  · apply (admissible_iff_root S hp hp' hs i _).mpr
    simp [mass_defect]
  intro d
  let P := replace (install S) i d
  let Q := routing S hp hp' hs
  let R := copyRouting S hp hp' hs
  have he : R.exposure i ≤ Q.exposure i :=
    Finset.sum_le_sum fun x _ ↦ Q.first_hit_mono R (copy_weight_le_route S) x i
  rw [← divergence_eq_missing_mass, gain_defect S hp hp' hs hc,
    gain_eq_exposures S hp hp' hs hc b c i d]
  constructor
  · rw [add_mul]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left he hb.le) c)
      ((divergence_eq_missing_mass P i).symm ▸ ENNReal.toReal_nonneg)
  · intro hd
    have hr := (divergence_eq_zero_iff P i).mpr (hd i)
    simp [P] at hr
    rw [hr, zero_mul, add_zero]

end ProgramEquilibrium
