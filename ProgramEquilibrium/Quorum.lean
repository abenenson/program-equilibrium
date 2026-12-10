module

public import ProgramEquilibrium.IndependentBenefit

/-! # Zero price for intermediate quorums of other contributors -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ} {b c : ℝ}

/-- Immediate defection with a fresh probability ε on each invocation. -/
noncomputable def bernoulliDefect (G : Network n) (i : Fin n) (ε : ℝ) (he : ε ≤ 1) : Program G i :=
  let w := ENNReal.ofReal ε
  let coin := PMF.ofFintype (fun a : Bool ↦ if a then 1-w else w) (by
    have hw : w ≤ 1 := ENNReal.ofReal_le_one.mpr he
    simp [tsub_add_cancel_of_le hw])
  fun _ ↦ coin.map Instruction.finish

theorem mass_bernoulli_defect (P : Profile G) (i : Fin n) {ε : ℝ} (he : ε ∈ Set.Icc 0 1)
    (a : Bool) : (mass (replace P i (bernoulliDefect G i ε he.2)) i a).toReal =
      if a then 1-ε else ε := by
  rw [← result_mass_enter, result_mass_step]
  simp only [enter, step, replace, Function.update_self, bernoulliDefect, avg_map, dispatch, result_mass_done]
  simp only [avg, tsum_fintype, Fintype.sum_bool, PMF.ofFintype_apply]
  cases a <;> simp [ENNReal.toReal_ofReal he.1,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr he.2) ENNReal.one_ne_top]

/-- Missing contributions include divergence. The independent indicator has this failure chance. -/
noncomputable def missingProb (P : Profile G) (x : Fin n) := 1 - (mass P x true).toReal

theorem missing_prob_mem (P : Profile G) (x : Fin n) : missingProb P x ∈ Set.Icc 0 1 := by
  have h := (le_add_self : mass P x true ≤ mass P x false + mass P x true).trans (mass_add_le_one ..)
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  simp only [ENNReal.toReal_one] at this
  exact ⟨sub_nonneg.mpr this, sub_le_self _ ENNReal.toReal_nonneg⟩

/-- The pure ε-defector makes every root miss a contribution with probability ε times its copy hit. -/
theorem missing_prob_bernoulli (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (i x : Fin n) {ε : ℝ}
    (he : ε ∈ Set.Icc 0 1) : missingProb (replace (install S) i (bernoulliDefect _ i ε he.2)) x =
      ε * (copyRouting S hp hp' hs).firstHit x i := by
  rw [missingProb, prob_contribute_replace S hp hp' hs hc i]
  simp only [divergence,
    mass_bernoulli_defect _ _ he, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Unit loss if fewer than k of the n−1 other roots contribute. -/
def quorumLoss (n k : ℕ) (s : Finset (Fin n)) : ℝ := if n-1 < k + s.card then 1 else 0

noncomputable def quorumPayoff (P : Profile G) (k : ℕ) (b c : ℝ) (i : Fin n) :=
  b * (1 - missingMean (missingProb P) (univ.erase i).toList (quorumLoss n k)) -
    c * (mass P i true).toReal

/-- A fully cooperating budgeted one-call profile under a quorum-of-others benefit. -/
def SustainsQuorum (S : Policies G) (k : ℕ) (p : ℝ) (b c : ℝ) : Prop :=
  WithinBudget S p ∧ Cooperates (install S) ∧ ∀ i (d : Program (OpenCalls n) i),
    quorumPayoff (replace (install S) i d) k b c i ≤ quorumPayoff (install S) k b c i

private theorem quorumPayoff_cooperates (P : Profile G) (hc : Cooperates P) {k : ℕ} (hk : k ≤ n-1)
    (i : Fin n) : quorumPayoff P k b c i = b-c := by
  have hz : missingProb P = fun _ ↦ 0 := funext fun x ↦ by simp [missingProb, hc x]
  simp [quorumPayoff, hz, hc _, missing_mean_zero, quorumLoss, Nat.not_lt.mpr hk]

/-- Every positive cost admits a profitable sufficiently rare immediate defection. -/
theorem SustainsQuorum.cost_nonpos {S : Policies G} {k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n-2)
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (h : SustainsQuorum S k p b c) : c ≤ 0 := by
  by_contra! hc
  let i : Fin n := ⟨0, by omega⟩
  let K : ℝ := (n-1).choose 2
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hpos : 0 < b * (K+1) := by positivity
  obtain ⟨ε, hε, hsmall⟩ := exists_between (lt_min one_pos (div_pos hc hpos))
  have he : ε ∈ Set.Icc 0 1 := ⟨hε.le, (lt_min_iff.mp hsmall).1.le⟩
  let P := replace (install S) i (bernoulliDefect _ i ε he.2)
  have hq (x) : missingProb P x ≤ ε := by
    rw [show missingProb P x = _ from missing_prob_bernoulli S hp hp' h.1 h.2.1 i x he]
    exact mul_le_of_le_one_right he.1 ((copyRouting S hp hp' h.1).first_hit_mem x i).2
  have hz := missing_mean_le_quadratic (missing_prob_mem P) he.1 hq (univ.erase i).toList
    (quorumLoss n k) (fun s ↦ by simp [quorumLoss]; split <;> norm_num)
    (by simp [quorumLoss]; omega) (fun x ↦ by simp [quorumLoss]; omega)
  have hl : (univ.erase i).toList.length = n-1 := by simp
  rw [hl] at hz
  have hN := h.2.2 i (bernoulliDefect _ i ε he.2)
  rw [quorumPayoff_cooperates _ h.2.1 (by omega), quorumPayoff,
    mass_bernoulli_defect _ _ he] at hN
  change b * (1 - missingMean (missingProb P) _ _) - c * (1-ε) ≤ b-c at hN
  have hlt := (lt_div_iff₀ hpos).mp (lt_min_iff.mp hsmall).2
  change _ ≤ K * ε^2 at hz
  nlinarith only [mul_le_mul_of_nonneg_left hz hb.le, mul_lt_mul_of_pos_right hlt hε,
    hN, mul_nonneg hb.le (sq_nonneg ε)]

/-- On every graph unconditional cooperation attains the zero price, and sustains any subsidy. -/
theorem exists_sustains_quorum_iff {k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n-2) (hp : 0 < p)
    (hp' : p < 1) (hb : 0 < b) : (∃ S : Policies G, SustainsQuorum S k p b c) ↔ c ≤ 0 := by
  constructor
  · rintro ⟨S,h⟩
    exact h.cost_nonpos hn hk hp hp' hb
  · intro hc
    let S : Policies G := fun _ ↦ PMF.pure (.stop true)
    have hfull : Cooperates (install S) := by
      intro x
      rw [← result_mass_enter, result_mass_step]
      simp [enter, step, install, S, PMF.pure_map, dispatch]
    refine ⟨S, fun x ↦ ?_, hfull, fun i d ↦ ?_⟩
    · simp [route, S, Plan.neighbor, PMF.pure_map, PMF.pure_apply]
    · rw [quorumPayoff_cooperates _ hfull (by omega), quorumPayoff]
      let P := replace (install S) i d
      have hzero : 0 ≤ missingMean (missingProb P) (univ.erase i).toList (quorumLoss n k) := by
        rw [← missing_mean_const (missingProb P) (univ.erase i).toList 0]
        exact missing_mean_mono (missing_prob_mem P) _ fun s ↦ by simp [quorumLoss]; split <;> norm_num
      have hown := (missing_prob_mem P i).1
      unfold missingProb at hown
      change b * (1 - missingMean (missingProb P) _ _) - c * (mass P i true).toReal ≤ b-c
      nlinarith only [mul_nonneg hb.le hzero, mul_nonpos_of_nonpos_of_nonneg hc hown]

end ProgramEquilibrium
