module

public import ProgramEquilibrium.Quorum
public import ProgramEquilibrium.Extremal

/-! # Incentives for symmetric benefits of independent roots

A benefit is specified by its loss from full provision as a function of the number
of missing contributors. The incentive inequality compares expected lost benefit with
saved contribution cost. The list of voters may include the beneficiary.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ} {b c : ℝ}

/-- The independent-root mean for a symmetric loss, with the missing count starting at k. -/
noncomputable def countMean (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) : ℝ :=
  match h with
  | [] => l k
  | a :: as => (1-a) * countMean as l k + a * countMean as l (k+1)

/-- On distinct roots the count recursion is exactly the existing missing-set expectation. -/
theorem missing_mean_card {V : Type*} [DecidableEq V] (q : V → ℝ) {xs : List V}
    (hx : xs.Nodup) (l : ℕ → ℝ) (t : Finset V) (ht : ∀ x ∈ xs, x ∉ t) :
    missingMean q xs (fun s ↦ l ((t ∪ s).card)) = countMean (xs.map q) l t.card := by
  induction xs generalizing t with
  | nil => simp [missingMean, countMean]
  | cons x xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hx
    have hxt := ht x List.mem_cons_self
    simp only [missingMean, List.map_cons, countMean, union_insert,
      ← insert_union, ih hxs t (fun y hy ↦ ht y (List.mem_cons_of_mem _ hy))]
    rw [ih hxs (insert x t), card_insert_of_notMem hxt]
    intro y hy
    simp only [mem_insert, not_or]
    exact ⟨fun e ↦ hnot (e ▸ hy), ht y (List.mem_cons_of_mem _ hy)⟩

/-- Nash incentive for a benefit with loss l(m) relative to full cooperation (l(0)=0).
The voters are executed independently, and a divergent execution misses its contribution. -/
def SustainsBenefit (S : Policies G) (voters : Fin n → List (Fin n)) (l : ℕ → ℝ)
    (p : ℝ) (b c : ℝ) : Prop :=
  WithinBudget S p ∧ Cooperates (install S) ∧ ∀ i (d : Program (OpenCalls n) i),
    let P := replace (install S) i d
    c * missingProb P i ≤ b * countMean ((voters i).map (missingProb P)) l 0

/-- The contributors to a benefit received from others. -/
noncomputable def otherVoters (i : Fin n) := (univ.erase i).toList

/-- All players, with the beneficiary listed first to condition on its contribution. -/
noncomputable def allVoters (i : Fin n) := i :: otherVoters i

/-- Subtracting the benefit at the remaining contribution count from its full value. -/
def benefitLoss (m : ℕ) (f : ℕ → ℝ) (k : ℕ) := f m - f (m-k)

theorem stop_budget :
    WithinBudget (fun _ ↦ PMF.pure (.stop true) : Policies G) p := by
  intro x
  simp [route, Plan.neighbor, PMF.pure_map, PMF.pure_apply]

theorem stop_cooperates : Cooperates (install (fun _ ↦ PMF.pure (.stop true) :
    Policies G)) := by
  intro x
  rw [← result_mass_enter, result_mass_step]
  simp [enter, step, install, PMF.pure_map, dispatch]

theorem count_mean_bounds {a b : ℝ} {xs : List ℝ} (hx : ∀ x ∈ xs, x ∈ Set.Icc 0 1)
    {l : ℕ → ℝ} {k : ℕ} (hl : ∀ r, k ≤ r → r ≤ k+xs.length → l r ∈ Set.Icc a b) :
    countMean xs l k ∈ Set.Icc a b := by
  induction xs generalizing k with
  | nil => simpa [countMean] using hl k le_rfl (by simp)
  | cons x xs ih =>
    have h := hx x List.mem_cons_self
    have ht := fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    have h₀ := ih ht (k := k) (fun r hr hr' ↦ hl r hr (by simp; omega))
    have h₁ := ih ht (k := k+1) (fun r hr hr' ↦ hl r (by omega) (by simp; omega))
    constructor <;> simp only [countMean]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h₀.1),
        mul_nonneg h.1 (sub_nonneg.mpr h₁.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h₀.2),
        mul_nonneg h.1 (sub_nonneg.mpr h₁.2)]

/-- Loss of a unit quorum benefit when r out of m voters are missing. -/
def quorumCountLoss (m k r : ℕ) : ℝ := if m < k+r then 1 else 0

private theorem quorum_bounds (m k r : ℕ) : quorumCountLoss m k r ∈ Set.Icc 0 1 := by
  unfold quorumCountLoss
  split <;> constructor <;> norm_num

theorem mapped_mem (P : Profile G) (xs : List (Fin n)) :
    ∀ a ∈ xs.map (missingProb P), a ∈ Set.Icc 0 1 := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact missing_prob_mem _ _

/-- With the beneficiary counted, every quorum short of unanimity has price zero. -/
theorem exists_sustains_own_quorum_iff (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n-1)
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    (∃ S : Policies G, SustainsBenefit S allVoters (quorumCountLoss n k) p b c) ↔ c ≤ 0 := by
  constructor
  · rintro ⟨S, h⟩
    by_contra! hc
    let i : Fin n := ⟨0, by omega⟩
    let K : ℝ := n.choose 2
    have hK : 0 ≤ K := Nat.cast_nonneg _
    have hpos : 0 < b * (K+1) := by positivity
    obtain ⟨s, hs, hsmall⟩ := exists_between (lt_min one_pos (div_pos hc hpos))
    have he : s ∈ Set.Icc 0 1 := ⟨hs.le, (lt_min_iff.mp hsmall).1.le⟩
    let P := replace (install S) i (bernoulliDefect _ i s he.2)
    have hq (x) : missingProb P x ≤ s := by
      rw [show missingProb P x = _ from missing_prob_bernoulli S hp hp' h.1 h.2.1 i x he]
      exact mul_le_of_le_one_right he.1 ((copyRouting S hp hp' h.1).first_hit_mem x i).2
    have hbound := missing_mean_le_quadratic (missing_prob_mem P) he.1 hq (allVoters i)
      (fun t ↦ quorumCountLoss n k t.card) (fun t ↦ (quorum_bounds ..).2)
      (by simp [quorumCountLoss]; omega) (fun x ↦ by simp [quorumCountLoss]; omega)
    have hdistinct : (allVoters i).Nodup := by simp [allVoters, otherVoters, nodup_toList]
    have heq := missing_mean_card (missingProb P) hdistinct (quorumCountLoss n k) ∅ (by simp)
    simp only [empty_union, card_empty] at heq
    have hlen : (allVoters i).length = n := by simp [allVoters, otherVoters]; omega
    rw [heq, hlen] at hbound
    have hown : missingProb P i = s := by
      simp [P, missingProb, mass_bernoulli_defect _ _ he]
    have hN := h.2.2 i (bernoulliDefect _ i s he.2)
    change c * missingProb P i ≤ _ at hN
    rw [hown] at hN
    change _ ≤ K*s^2 at hbound
    have hlt := (lt_div_iff₀ hpos).mp (lt_min_iff.mp hsmall).2
    nlinarith only [hN, mul_le_mul_of_nonneg_left hbound hb.le, mul_lt_mul_of_pos_right hlt hs,
      mul_nonneg hb.le (sq_nonneg s)]
  · intro hc
    refine ⟨_, stop_budget, stop_cooperates, fun i d ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hc (missing_prob_mem _ _).1).trans
      (mul_nonneg hb.le (count_mean_bounds (mapped_mem _ _) (fun _ _ _ ↦ quorum_bounds ..)).1)

/-- When all n contributions are required, the sharp price on every graph is one. -/
theorem exists_sustains_own_unanimity_iff (hn : 0 < n) (hb : 0 < b) :
    (∃ S : Policies G, SustainsBenefit S allVoters (quorumCountLoss n n) p b c) ↔ c ≤ b := by
  constructor
  · rintro ⟨S, h⟩
    let i : Fin n := ⟨0, hn⟩
    have hd := h.2.2 i (defect _ i)
    simp only [missingProb, mass_defect, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,
      sub_zero, mul_one] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left
      (count_mean_bounds (mapped_mem _ _) (fun _ _ _ ↦ quorum_bounds ..)).2 hb.le).trans_eq
      (mul_one b))
  · intro hc
    refine ⟨_, stop_budget, stop_cooperates, fun i d ↦ ?_⟩
    let P := replace (install (fun _ ↦ PMF.pure (.stop true) : Policies G)) i d
    let xs := (otherVoters i).map (missingProb P)
    have h₀ := (count_mean_bounds (mapped_mem P (otherVoters i))
      (k := 0) (fun r _ _ ↦ quorum_bounds n n r)).1
    have h₁ : countMean xs (quorumCountLoss n n) 1 ∈ Set.Icc 1 1 :=
      count_mean_bounds (mapped_mem P _) fun r hr _ ↦ by
        simp [quorumCountLoss, show n < n+r by omega]
    have hs := missing_prob_mem P i
    change c * missingProb P i ≤ b * ((1-missingProb P i)*countMean xs _ 0 +
      missingProb P i * countMean xs _ 1)
    rw [le_antisymm h₁.2 h₁.1, mul_one]
    exact (mul_le_mul_of_nonneg_right hc hs.1).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.2) h₀)) hb.le)

private theorem missingMean_const_sub {V : Type*} [DecidableEq V]
    (q : V → ℝ) (xs : List V) (v : ℝ) (f : Finset V → ℝ) :
    missingMean q xs (fun s ↦ v-f s) = v-missingMean q xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [missingMean, missingMean, ih, ih (fun s ↦ f (insert x s))]
    ring

/-- Expected payoff under independent root runs, with divergence counted as a missed
contribution. The benefit depends on the number of contributors among the listed voters. -/
noncomputable def symmetricPayoff (P : Profile G) (xs : List (Fin n)) (f : ℕ → ℝ)
    (b c : ℝ) (i : Fin n) :=
  b * missingMean (missingProb P) xs (fun s ↦ f (xs.length-s.card)) - c*(mass P i true).toReal

/-- The independent-root payoff comparison for any cooperating machine, written as a loss. -/
theorem benefit_incentive_iff_payoff (M : Profile G) (hc : Cooperates M) (i : Fin n)
    (d : Program G i) (voters : Fin n → List (Fin n)) {m : ℕ}
    (hlen : ∀ i, (voters i).length = m) (hd : ∀ i, (voters i).Nodup) (f : ℕ → ℝ) :
    let P := replace M i d
    c * missingProb P i ≤ b * countMean ((voters i).map (missingProb P)) (benefitLoss m f) 0 ↔
      symmetricPayoff P (voters i) f b c i ≤ symmetricPayoff M (voters i) f b c i := by
  let P := replace M i d
  have hz : missingProb M = fun _ ↦ 0 := funext fun x ↦ by simp [missingProb, hc x]
  have he := missing_mean_card (missingProb P) (hd i) (benefitLoss m f) ∅ (by simp)
  simp only [empty_union, card_empty, benefitLoss, missingMean_const_sub] at he
  simp only [symmetricPayoff, hlen, hz, missing_mean_zero, card_empty, Nat.sub_zero, hc i,
    ENNReal.toReal_one, mul_one]
  change c * missingProb P i ≤ b * countMean _ _ 0 ↔ b * missingMean (missingProb P) _ _ -
      c*(mass P i true).toReal ≤ b*f m-c
  rw [← he, missingProb]
  constructor <;> intro h <;> linarith only [h]

/-- The saved-cost test for a normalized loss is exactly the payoff comparison against
unrestricted replacements for the original, unnormalized benefit. -/
theorem sustains_benefit_iff_payoff (S : Policies G) (voters : Fin n → List (Fin n)) {m : ℕ}
    (hlen : ∀ i, (voters i).length = m) (hd : ∀ i, (voters i).Nodup) (f : ℕ → ℝ) :
    SustainsBenefit S voters (benefitLoss m f) p b c ↔
      WithinBudget S p ∧ Cooperates (install S) ∧ ∀ i (d : Program (OpenCalls n) i),
        symmetricPayoff (replace (install S) i d) (voters i) f b c i ≤
          symmetricPayoff (install S) (voters i) f b c i := by
  unfold SustainsBenefit
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hc
  apply forall_congr'
  intro i
  apply forall_congr'
  intro d
  exact benefit_incentive_iff_payoff _ hc i d voters hlen hd f

end ProgramEquilibrium
