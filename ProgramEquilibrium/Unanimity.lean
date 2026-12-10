module

public import ProgramEquilibrium.IndependentRoots
public import ProgramEquilibrium.CopyCycle

/-! # Incentives when a player benefits only if every other root contributes -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ}

/-- Benefit for unanimous contribution by the other roots, less the player's own cost. -/
noncomputable def unanimityPayoff (P : Profile G) (b c : ℝ) (i : Fin n) :=
  b * (jointMass P (univ.erase i) (fun _ ↦ true)).toReal - c * (mass P i true).toReal

/-- Full cooperation in a budgeted equilibrium for the unanimity-of-others payoff. -/
def SustainsUnanimity (S : Policies G) (p : ℝ) (b c : ℝ) : Prop :=
  WithinBudget S p ∧ Cooperates (install S) ∧ ∀ i (d : Program (OpenCalls n) i),
    unanimityPayoff (replace (install S) i d) b c i ≤ unanimityPayoff (install S) b c i

/-- Probability of losing unanimity of the other roots under constant defection and copy routing. -/
noncomputable def Routing.unanimityPrice {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (Q : Routing V p) (i : V) := 1 - ∏ x ∈ univ.erase i, (1 - Q.firstHit x i)

theorem unanimity_payoff_eq (P : Profile G) (b c : ℝ) (i : Fin n) :
    unanimityPayoff P b c i =
      b * (∏ x ∈ univ.erase i, (mass P x true).toReal) - c * (mass P i true).toReal := by
  simp only [unanimityPayoff, joint_mass_eq_prod, ENNReal.toReal_prod]

/-- Endpoint chord inequality for the loss of unanimity: thinning each independent loss
by s costs at least s times the probability of any loss at full strength. -/
theorem thinning_unanimity {V : Type*} (t : Finset V) (h : V → ℝ)
    (hh : ∀ x, h x ∈ Set.Icc 0 1) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (∏ x ∈ t, (1 - s * h x)) ≤ 1 - s + s * ∏ x ∈ t, (1 - h x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [prod_insert hx, prod_insert hx]
    have hp : (∏ y ∈ t, (1 - h y)) ≤ 1 :=
      prod_le_one₀ (fun y _ ↦ sub_nonneg.mpr (hh y).2) (fun y _ ↦ sub_le_self _ (hh y).1)
    have hpos : 0 ≤ 1 - s * h x := sub_nonneg.mpr
      ((mul_le_of_le_one_left (hh x).1 hs.2).trans (hh x).2)
    apply (mul_le_mul_of_nonneg_left ih hpos).trans
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (hh x).1)
      (sub_nonneg.mpr hp)]

/-- All unilateral deviations, including divergence, are deterred exactly when constant
defection is deterred at every player. The joint payoff uses independent root runs. -/
theorem sustains_unanimity_iff (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) {b c : ℝ} (hb : 0 < b) :
    SustainsUnanimity S p b c ↔ ∀ i, c / b ≤ (copyRouting S hp hp' hs).unanimityPrice i := by
  let R := copyRouting S hp hp' hs
  let Q := routing S hp hp' hs
  have hbase (i) : unanimityPayoff (install S) b c i = b - c := by
    simp [unanimity_payoff_eq, hc _]
  constructor
  · intro h i
    have hd := h.2.2 i (defect _ i)
    rw [hbase, unanimity_payoff_eq] at hd
    simp only [prob_contribute_replace S hp hp' hs hc, mass_defect, divergence,
      add_zero, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero,
      sub_self, sub_zero, mul_one, mul_zero] at hd
    apply (div_le_iff₀ hb).mpr
    unfold Routing.unanimityPrice
    linarith
  · intro h
    refine ⟨hs, hc, fun i d ↦ ?_⟩
    let P := replace (install S) i d
    let q := (mass P i false).toReal
    let r := divergence P i
    let s := q + r
    have hr : 0 ≤ r := by dsimp [r]; rw [divergence_eq_missing_mass]; positivity
    have hown : (mass P i true).toReal = 1 - s := by dsimp [s,q,r,divergence]; ring
    have hs' : s ∈ Set.Icc 0 1 :=
      ⟨add_nonneg ENNReal.toReal_nonneg hr, by linarith [ENNReal.toReal_nonneg (a := mass P i true)]⟩
    have hprod : (∏ x ∈ univ.erase i, (mass P x true).toReal) ≤
        ∏ x ∈ univ.erase i, (1 - s * R.firstHit x i) := by
      apply prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
      intro x _
      have he := prob_contribute_replace S hp hp' hs hc i d x
      change (mass P x true).toReal = 1 - R.firstHit x i * q - Q.firstHit x i * r at he
      have hcomp := Q.first_hit_mono R (copy_weight_le_route S) x i
      dsimp only [s]
      nlinarith only [he, mul_le_mul_of_nonneg_right hcomp hr]
    have hchord := hprod.trans (thinning_unanimity _ _ (fun x ↦ R.first_hit_mem x i) hs')
    have hi := (div_le_iff₀ hb).mp (h i)
    change c ≤ (1 - ∏ x ∈ univ.erase i, (1 - R.firstHit x i)) * b at hi
    rw [hbase, unanimity_payoff_eq]
    change b * (∏ x ∈ univ.erase i, (mass P x true).toReal) - c * (mass P i true).toReal ≤ _
    rw [hown]
    nlinarith only [mul_le_mul_of_nonneg_left hchord hb.le, mul_le_mul_of_nonneg_left hi hs'.1]

end ProgramEquilibrium
