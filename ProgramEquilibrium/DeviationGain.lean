module

public import ProgramEquilibrium.FalseReply
public import ProgramEquilibrium.Exposure

/-! # Payoff gain from arbitrary unilateral replacements in a cooperating profile -/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal
variable {n : ℕ} {G : Network n}

theorem divergence_eq_missing_mass (P : Profile G) (i : Fin n) :
    divergence P i = (1 - (mass P i false + mass P i true)).toReal := by
  rw [ENNReal.toReal_sub_of_le (mass_add_le_one P i) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_add (mass_ne_top P i false) (mass_ne_top P i true), divergence]

/-- The constant-defection replacement returns immediately at its own root. -/
theorem mass_defect (P : Profile G) (i : Fin n) (a : Bool) :
    mass (replace P i (defect G i)) i a = if a = false then 1 else 0 := by
  rw [← result_mass_enter, result_mass_step]
  simp [enter, step, replace, defect, PMF.pure_map, dispatch]

/-- Each missing contribution is accounted for by a returned defection or by divergence. -/
theorem prob_contribute_replace (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (i : Fin n)
    (d : Program (OpenCalls n) i) (x : Fin n) :
    let P := replace (install S) i d
    (mass P x true).toReal = 1 - (copyRouting S hp hp' hs).firstHit x i * (mass P i false).toReal
      - (routing S hp hp' hs).firstHit x i * divergence P i := by
  let P := replace (install S) i d
  calc
    _ = 1 - (mass P x false).toReal - divergence P x := by unfold divergence; ring
    _ = _ := by rw [prob_false_replace_eq_first_hit S hp hp' hs hc i d x,
                  divergence_replace_eq_first_hit S hp hp' hs i d x]

/-- Exact gain, including separate propagation coefficients for defection and divergence. -/
theorem gain_eq_exposures (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (b c : ℝ) (i : Fin n)
    (d : Program (OpenCalls n) i) :
    gain (install S) b c i d =
      (mass (replace (install S) i d) i false).toReal * (c - b * (copyRouting S hp hp' hs).exposure i) +
      divergence (replace (install S) i d) i * (c - b * (routing S hp hp' hs).exposure i) := by
  simp only [gain, payoff, hc _, ENNReal.toReal_one, prob_contribute_replace S hp hp' hs hc i d,
    Routing.first_hit_self, one_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Routing.exposure]
  ring

/-- Constant defection saves the cost and loses exactly the copy-routing exposure in benefits. -/
theorem gain_defect (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (b c : ℝ) (i : Fin n) :
    gain (install S) b c i (defect (OpenCalls n) i) =
      c - b * (copyRouting S hp hp' hs).exposure i := by
  rw [gain_eq_exposures S hp hp' hs hc, divergence]
  simp [mass_defect]

end ProgramEquilibrium
