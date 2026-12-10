module

public import ProgramEquilibrium.BenefitComparison
public import ProgramEquilibrium.ColumnMajorization
public import ProgramEquilibrium.CompactExposure

/-! # Sharp symmetric supermodular prices

The geometric column maximizes the least column loss. A routing outside the
full-budget spanning cycles falls strictly short for every positive top marginal.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset
variable {n : ℕ} {p : ℝ}

private theorem range_toFinset (m : ℕ) : (List.range m).toFinset = range m := by ext; simp

private theorem range_list_perm (m : ℕ) : (range m).toList.Perm (List.range m) := by
  simpa only [range_toFinset] using List.toFinset_toList (List.nodup_range (n := m))

theorem antitone_increment_loss {m : ℕ} {f : ℕ → ℝ} (hf : Monotone f)
    (hconv : MonotoneOn (increment f) (Set.Iio m)) :
    Antitone (increment (benefitLoss m f)) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j+1 < m
  · rw [increment_benefit_loss hj, increment_benefit_loss (by omega : j < m)]
    apply hconv <;> (try simp only [Set.mem_Iio]) <;> omega
  · have he : increment (benefitLoss m f) (j+1) = 0 := by
      simp [increment, benefitLoss, show m-(j+1) = 0 by omega, show m-(j+1+1) = 0 by omega]
    rw [he]
    exact sub_nonneg.mpr (benefit_loss_mono m hf (Nat.le_succ j))

/-- Apply the quantitative sorted comparison to a first-hit column satisfying
the geometric subset bounds, retaining the strict total deficit. -/
theorem Routing.column_loss_deficit (Q : Routing (Fin n) p) (hn : 2 ≤ n) (i : Fin n)
    (hi : ∀ s : Finset (Fin n), i ∉ s → ∑ x ∈ s, Q.firstHit x i ≤ ∑ j ∈ range s.card, p^(j+1))
    {l : ℕ → ℝ} (hl : Monotone l) (ha : Antitone (increment l)) :
    (1-p)^(n-1-1) * increment l 0 * (threshold n p - Q.exposure i) ≤
      countMean (cycleColumn n p) l 0 - countMean (Q.hitColumn i) l 0 := by
  classical
  let m := n-1
  let H x := Q.firstHit x i
  let cmp x y := decide (H y ≤ H x)
  let xs := (otherVoters i).mergeSort cmp
  have hperm : xs.Perm (otherVoters i) := List.mergeSort_perm _ _
  have hlen : xs.length = m := by simpa [otherVoters, m] using hperm.length_eq
  have hdistinct := hperm.nodup_iff.mpr (nodup_toList (univ.erase i))
  have hsorted := List.pairwise_mergeSort (le := cmp)
    (by intro x y z; simp [cmp]; exact fun h₁ h₂ ↦ h₂.trans h₁)
    (by intro x y; simpa [cmp] using le_total (H y) (H x)) (otherVoters i)
  let e (j : ℕ) := (xs[j]?).getD i
  let h j := H (e j)
  let g (j : ℕ) := p^(j+1)
  have hej {j} (hj : j < m) : e j = xs[j]'(by omega) := by
    simp [e, List.getElem?_eq_getElem (by omega : j < xs.length)]
  have htake (k) (hk : k ≤ m) : (List.range k).map e = xs.take k := by
    apply List.ext_getElem
    · simp [hlen, min_eq_left hk]
    · intro j hj _
      simp only [List.length_map, List.length_range] at hj
      simp [hej (hj.trans_le hk)]
  have hnodup (k) : (xs.take k).Nodup := hdistinct.sublist (List.take_sublist ..)
  have hpre (k) (hk : k ≤ m) :
      ∑ j ∈ range k, h j = ∑ x ∈ (xs.take k).toFinset, H x := by
    rw [List.sum_toFinset _ (hnodup k), ← htake k hk, List.map_map]
    simpa [h, Function.comp_def, range_toFinset] using
      (List.sum_toFinset h (List.nodup_range (n := k)))
  have hcard (k) (hk : k ≤ m) : (xs.take k).toFinset.card = k := by
    simp [List.toFinset_card_of_nodup (hnodup k), hlen, min_eq_left hk]
  have havoid : i ∉ xs := by simp [hperm.mem_iff, otherVoters]
  have hprefix (k) (hk : k ≤ m) : ∑ j ∈ range k, h j ≤ ∑ j ∈ range k, g j := by
    rw [hpre k hk]
    simpa only [hcard k hk, H, g] using hi (xs.take k).toFinset
      (fun hh ↦ havoid (List.mem_of_mem_take (List.mem_toFinset.mp hh)))
  have hfull : (xs.take m).toFinset = univ.erase i := by
    rw [List.take_of_length_le hlen.le]
    ext x
    simp [hperm.mem_iff, otherVoters]
  have hsum := hpre m le_rfl
  rw [hfull] at hsum
  have hs (j) (hj : j+1 < m) : h (j+1) ≤ h j := by
    change xs.Pairwise _ at hsorted
    have hp := List.pairwise_iff_getElem.mp hsorted (i := j) (j := j+1)
      (by omega) (by omega) (by omega)
    simpa [h, hej hj, hej (by omega : j < m), cmp] using hp
  have hb (j) (hj : j < m) : h j ∈ Set.Icc 0 p := by
    have hnot : e j ≠ i := fun eq ↦ havoid (eq ▸ (hej hj ▸ List.getElem_mem ..))
    refine ⟨(Q.first_hit_mem ..).1, ?_⟩
    change Q.firstHit (e j) i ≤ p
    rw [Q.first_hit_of_ne hnot]
    simpa using Q.weighted_le (e j) zero_le_one (fun y ↦ (Q.first_hit_mem y i).2)
  have hg (j) : g j ∈ Set.Icc 0 p := ⟨pow_nonneg Q.positive.le _, by
    rw [show g j = p^j*p from pow_succ ..]
    exact mul_le_of_le_one_left Q.positive.le (pow_le_one₀ Q.positive.le Q.lt_one.le)⟩
  have he := voter_mean_ge_of_prefix (by dsimp [m]; omega : 0 < m) Q.lt_one.le hb
    (fun j _ ↦ hg j) hs (fun j _ ↦ pow_le_pow_of_le_one Q.positive.le Q.lt_one.le (by omega))
    hprefix hl ha
  have hpcol : ((range m).toList.map h).Perm (Q.hitColumn i) := by
    apply ((range_list_perm m).map h).trans
    change ((List.range m).map (H ∘ e)).Perm ((otherVoters i).map H)
    rw [← List.map_map, htake m le_rfl, List.take_of_length_le hlen.le]
    exact hperm.map H
  change _ ≤ _ - countMean ((range m).toList.map h) l 0 at he
  rw [count_mean_perm hpcol, hsum] at he
  exact he

/-- A noncycle leaves a strict loss deficit at some target for every strictly positive
top marginal and nondecreasing supermodular benefit. -/
theorem Routing.exists_column_loss_lt (Q : Routing (Fin n) p) (hn : 2 ≤ n)
    (hcy : ¬ ∃ σ, Q.OnCycle σ) {l : ℕ → ℝ} (hl : Monotone l) (ha : Antitone (increment l))
    (hw : 0 < increment l 0) :
    ∃ i, countMean (Q.hitColumn i) l 0 < countMean (cycleColumn n p) l 0 := by
  obtain ⟨i, hi, ht⟩ := Q.exists_strict_column hn hcy
  exact ⟨i, sub_pos.mp ((mul_pos (mul_pos (pow_pos (sub_pos.mpr Q.lt_one) _) hw)
    (sub_pos.mpr ht)).trans_le (Q.column_loss_deficit hn i hi hl ha))⟩

variable {G : Network n} {q : ℝ} {b c : ℝ}

/-- Some column's expected loss is bounded by the geometric column at every real budget. -/
theorem Routing.exists_column_loss_le (R : Routing (Fin n) p) (hn : 2 ≤ n)
    {f : ℕ → ℝ} (hf : Monotone f) (hc : MonotoneOn (increment f) (Set.Iio (n-1))) :
    ∃ i, countMean (R.hitColumn i) (benefitLoss (n-1) f) 0 ≤
      countMean (cycleColumn n p) (benefitLoss (n-1) f) 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := R.exists_column_prefix_le
  have hd := R.column_loss_deficit hn i hi (benefit_loss_mono _ hf) (antitone_increment_loss hf hc)
  have htotal := hi (univ.erase i) (by simp)
  change R.exposure i ≤ _ at htotal
  simp only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at htotal
  have hw := sub_nonneg.mpr (benefit_loss_mono (n-1) hf (Nat.le_succ 0))
  have hnon := mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr R.lt_one.le) (n-1-1)) hw)
    (sub_nonneg.mpr htotal)
  exact ⟨i,sub_nonneg.mp (hnon.trans hd)⟩

/-- Universal supermodular price ceiling, including benefits constant on reachable counts. -/
theorem SustainsBenefit.supermodular_ceiling (hn : 2 ≤ n) (hp : 0 < q) (hp' : q < 1)
    (hb : 0 < b) {f : ℕ → ℝ} (hf : Monotone f) (hc : MonotoneOn (increment f) (Set.Iio (n-1)))
    {S : Policies G} (h : SustainsBenefit S otherVoters (benefitLoss (n-1) f) q b c) :
    c/b ≤ countMean (cycleColumn n q) (benefitLoss (n-1) f) 0 := by
  obtain ⟨i,hi⟩ := (copyRouting S hp hp' h.1).exists_column_loss_le hn hf hc
  exact ((sustains_benefit_supermodular_iff S hp hp' h.1 h.2.1 hb hf hc).mp h i).trans hi

/-- Every equilibrium at the supermodular threshold is a full-budget spanning copy cycle. -/
theorem supermodular_at_threshold_iff (hn : 2 ≤ n) (hp : 0 < q) (hp' : q < 1)
    (hb : 0 < b) {f : ℕ → ℝ} (hf : Monotone f) (hc : MonotoneOn (increment f) (Set.Iio (n-1)))
    (hw : 0 < increment (benefitLoss (n-1) f) 0)
    (ht : c/b = countMean (cycleColumn n q) (benefitLoss (n-1) f) 0) (S : Policies G) :
    SustainsBenefit S otherVoters (benefitLoss (n-1) f) q b c ↔
      ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle q hp'.le σ hσ.1 := by
  constructor
  · intro h
    let R := copyRouting S hp hp' h.1
    obtain ⟨σ, hσ⟩ : ∃ σ, R.OnCycle σ := by
      by_contra he
      obtain ⟨i, hi⟩ := R.exists_column_loss_lt hn he (benefit_loss_mono _ hf)
        (antitone_increment_loss hf hc) hw
      exact hi.not_ge (ht ▸ (sustains_benefit_supermodular_iff S hp hp' h.1 h.2.1 hb hf hc).mp h i)
    have hwt (x) : R.weight x (σ x) = q := by simp [hσ.2]
    have hspan := (spanning_cycle_iff (G := G) σ).mpr
      ⟨fun x ↦ allowed_of_copy_weight_pos S (by
        change 0 < R.weight x (σ x); rw [hwt]; exact R.positive),
       hσ.1⟩
    exact ⟨σ,hspan,eq_copy_cycle_of_full_weight S hp hp' h.1 h.2.1 σ hspan.1 hwt⟩
  · rintro ⟨σ,hσ,rfl⟩
    exact sustains_benefit_supermodular_copy_cycle hp hp' hσ hb hf hc ht.le

theorem continuous_column_loss (xs : List (Fin n)) (l : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    Continuous (fun H : Fin n → Fin n → ℝ ↦ countMean (xs.map (fun x ↦ H x i)) l k) := by
  induction xs generalizing k with
  | nil => exact continuous_const
  | cons x xs ih =>
    simp only [List.map_cons, countMean]
    exact ((continuous_const.sub (by fun_prop)).mul (ih k)).add ((by fun_prop : Continuous
      (fun H : Fin n → Fin n → ℝ ↦ H x i)).mul (ih (k+1)))

/-- Compactness gives a uniform strict supermodular price gap on each non-Hamiltonian graph. -/
theorem supermodular_strict_gap (hn : 2 ≤ n) (hp : 0 < q) (hp' : q < 1)
    {f : ℕ → ℝ} (hf : Monotone f) (hc : MonotoneOn (increment f) (Set.Iio (n-1)))
    (hw : 0 < increment (benefitLoss (n-1) f) 0) (hG : ¬ ∃ σ, SpanningCycle G σ) :
    ∃ t < countMean (cycleColumn n q) (benefitLoss (n-1) f) 0, ∀ b c : ℝ, 0 < b →
      ∀ S : Policies G, SustainsBenefit S otherVoters (benefitLoss (n-1) f) q b c → c/b ≤ t := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let l := benefitLoss (n-1) f
  let score (H : Fin n → Fin n → ℝ) := univ.inf' univ_nonempty fun i ↦
    countMean ((otherVoters i).map (fun x ↦ H x i)) l 0
  have hcont : Continuous score := Continuous.finset_inf'_apply univ_nonempty
    fun i _ ↦ continuous_column_loss _ _ _ i
  obtain ⟨R,hE,hmax⟩ := Routing.exists_max_hit_score G (by exact_mod_cast hp : 0 < (q:ℝ))
    (by exact_mod_cast hp') score hcont
  have hcy : ¬ ∃ σ, R.OnCycle σ := by
    rintro ⟨σ,hσ⟩
    exact hG ⟨σ,(spanning_cycle_iff σ).mpr ⟨fun x ↦ hE x _ (by simp [hσ.2, R.positive]),hσ.1⟩⟩
  obtain ⟨i, hi⟩ := R.exists_column_loss_lt hn hcy (benefit_loss_mono _ hf)
    (antitone_increment_loss hf hc) hw
  refine ⟨score R.firstHit,(inf'_le _ (mem_univ i)).trans_lt hi,fun b c hb S h ↦ ?_⟩
  exact (le_inf' _ _ fun j _ ↦
    (sustains_benefit_supermodular_iff S hp hp' h.1 h.2.1 hb hf hc).mp h j).trans
      (hmax (copyRouting S hp hp' h.1) (fun _ _ ↦ allowed_of_copy_weight_pos S))

/-- For a monotone convex benefit, a positive top marginal is equivalent to the
benefit being nonconstant on the attainable contributor counts. -/
theorem positive_top_iff_nonconstant {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ}
    (hf : Monotone f) (hc : MonotoneOn (increment f) (Set.Iio m)) :
    0 < increment (benefitLoss m f) 0 ↔ f 0 < f m := by
  rw [increment_benefit_loss hm]
  have hlast : m-(0+1)+1 = m := by omega
  constructor
  · intro h
    unfold increment at h
    rw [hlast] at h
    exact (hf (Nat.zero_le _)).trans_lt (sub_pos.mp h)
  · intro h
    by_contra! hz
    have he (k) (hk : k ≤ m) : f k = f 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hi := (hc (show k ∈ Set.Iio m by exact hk)
          (show m-(0+1) ∈ Set.Iio m by change _ < m; omega) (by omega)).trans hz
        exact ((hf (Nat.le_succ k)).antisymm' (sub_nonpos.mp hi)).trans (ih (by omega))
    exact h.ne (he m le_rfl).symm

end ProgramEquilibrium
