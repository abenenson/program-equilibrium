module

public import ProgramEquilibrium.Oracle
public import ProgramEquilibrium.AdaptivePrice

/-! # Exact equilibrium tests by immediate Bernoulli replacements -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {b c : ℝ}

/-- Replace a player's program by an immediate Bernoulli draw with the same own
contribution probability as the proposed deviation. -/
noncomputable abbrev matchedBernoulli (P : Profile G) (i : Fin n) (d : Program G i) : Profile G :=
  replace P i (bernoulliDefect G i (missingProb (replace P i d) i)
    (missing_prob_mem (replace P i d) i).2)

/-- Replace divergence by immediate defection. The deviator contributes with its original
probability, and every other root's contribution mass can only increase. -/
theorem bernoulli_dominates (P : Profile G) (i : Fin n) (d : Program G i) :
    (mass (matchedBernoulli P i d) i true).toReal = (mass (replace P i d) i true).toReal ∧
      ∀ x, (mass (replace P i d) x true).toReal ≤ (mass (matchedBernoulli P i d) x true).toReal := by
  let R := replace P i d
  let q := missingProb R i
  have hq := missing_prob_mem R i
  let B := replace P i (bernoulliDefect G i q hq.2)
  have hB := mass_bernoulli_defect P i hq
  have hown : (mass B i true).toReal = (mass R i true).toReal := by
    simpa [B, q, missingProb] using hB true
  refine ⟨hown, fun x ↦ ENNReal.toReal_mono (mass_ne_top B x true) ?_⟩
  apply mass_le_of_oracle_le R B i (fun y hy ↦ by simp [R,B,replace,hy])
  intro a
  apply (ENNReal.toReal_le_toReal (mass_ne_top R i a) (mass_ne_top B i a)).mp
  cases a with
  | true => exact hown.ge
  | false =>
    have hm := ENNReal.toReal_mono ENNReal.one_ne_top (mass_add_le_one R i)
    rw [ENNReal.toReal_add (mass_ne_top R i false) (mass_ne_top R i true), ENNReal.toReal_one] at hm
    change _ ≤ (mass (replace P i _) i false).toReal
    rw [hB false]
    change _ ≤ 1 - (mass R i true).toReal
    linarith

private theorem terminates_of_cooperates {P : Profile G} (hc : Cooperates P) : Terminates P :=
  fun i ↦ (mass_add_le_one P i).antisymm (by rw [hc i]; exact le_add_self)

/-- Bernoulli loss at root x when the fresh replacement at i immediately defects with probability q. -/
noncomputable def oracleLoss (P : Profile G) (i x : Fin n) (q : ℝ) (hq : q ≤ 1) :=
  missingProb (replace P i (bernoulliDefect G i q hq)) x

theorem bernoulli_payoff_le_iff (P : Profile G) (hc : Cooperates P) (hb : 0 < b)
    (i : Fin n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    payoff (replace P i (bernoulliDefect G i q hq.2)) b c i ≤ payoff P b c i ↔
      (c/b)*q ≤ ∑ x ∈ univ.erase i, oracleLoss P i x q hq.2 := by
  simp only [payoff, hc _, ENNReal.toReal_one, oracleLoss, missingProb, sum_sub_distrib,
    mass_bernoulli_defect _ _ hq true, ↓reduceIte, mul_one]
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  ring_nf
  constructor <;> intro h <;> linarith

/-- Additive Nash for a fully cooperating profile is equivalent to the scalar Bernoulli tests.
There is no honest call budget assumption. -/
theorem nash_iff_bernoulli (P : Profile G) (hc : Cooperates P) (hb : 0 < b) :
    Nash P b c ↔ ∀ i q (hq : q ∈ Set.Icc 0 1),
      (c/b)*q ≤ ∑ x ∈ univ.erase i, oracleLoss P i x q hq.2 := by
  constructor
  · exact fun h i q hq ↦ (bernoulli_payoff_le_iff P hc hb i q hq).mp (h.2 i _)
  · intro h
    refine ⟨terminates_of_cooperates hc, fun i d ↦ ?_⟩
    let R := replace P i d
    have hq := missing_prob_mem R i
    obtain ⟨ho,hm⟩ := bernoulli_dominates P i d
    apply le_trans _ ((bernoulli_payoff_le_iff P hc hb i _ hq).mpr (h i _ hq))
    unfold payoff
    rw [ho]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ ↦ hm x)) hb.le) _

/-- For a unanimity benefit the exact Bernoulli test is the product of the surviving
contribution probabilities. It also applies at the universal unanimity threshold. -/
theorem unanimity_nash_iff_bernoulli (P : Profile G) (hc : Cooperates P) (hb : 0 < b) :
    UnanimityNash P b c ↔ ∀ i q (hq : q ∈ Set.Icc 0 1),
      (∏ x ∈ univ.erase i, (1-oracleLoss P i x q hq.2)) ≤ 1-(c/b)*q := by
  have test (i q) (hq : q ∈ Set.Icc 0 1) :
      unanimityPayoff (replace P i (bernoulliDefect G i q hq.2)) b c i ≤ unanimityPayoff P b c i ↔
        (∏ x ∈ univ.erase i, (1-oracleLoss P i x q hq.2)) ≤ 1-(c/b)*q := by
    simp only [unanimity_payoff_eq, hc _, ENNReal.toReal_one, prod_const_one, oracleLoss,
      missingProb, sub_sub_cancel, mass_bernoulli_defect _ _ hq true, ↓reduceIte, mul_one]
    conv_rhs => rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hb]
    constructor <;> intro h <;> linarith
  constructor
  · exact fun h i q hq ↦ (test i q hq).mp (h.2 i _)
  · intro h
    refine ⟨terminates_of_cooperates hc, fun i d ↦ ?_⟩
    let R := replace P i d
    have hq := missing_prob_mem R i
    obtain ⟨ho,hm⟩ := bernoulli_dominates P i d
    apply le_trans _ ((test i _ hq).mpr (h i _ hq))
    simp only [unanimity_payoff_eq]
    rw [ho]
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun x _ ↦ hm x)

/-- The unanimity threshold reduces to a one-parameter product test at each target. -/
theorem unanimity_nash_at_threshold_iff (P : Profile G) (hc : Cooperates P) (hb : 0 < b)
    {p : ℝ} (hU : c / b = unanimityThreshold n p) :
    UnanimityNash P b c ↔ ∀ i q (hq : q ∈ Set.Icc 0 1),
      (∏ x ∈ univ.erase i, (1-oracleLoss P i x q hq.2)) ≤ 1-unanimityThreshold n p*q :=
  hU ▸ unanimity_nash_iff_bernoulli P hc hb

end ProgramEquilibrium
