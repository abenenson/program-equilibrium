module

public import ProgramEquilibrium.CompactExposure
public import ProgramEquilibrium.Game
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A quantitative exposure gap from the longest directed cycle

Sample one successor per vertex. The sampled successors can be used until the
first repeated vertex. A repeat at step k costs at least p^k - p^n discoveries,
in discounted units. Every sampled function has a periodic orbit.
-/

@[expose] public section
namespace ProgramEquilibrium.Routing
open Finset Function
variable {n : ℕ} {p : ℝ}

/-- An upper bound on simple cycle length, with length one allowed for an unused row.
Selecting one allowed successor per vertex realizes every simple cycle by fixing
the vertices outside it. A transient point has minimal period zero. -/
def CycleLengthBound (G : Network n) (L : ℕ) : Prop :=
  ∀ f : Fin n → Fin n, (∀ x, f x = x ∨ G x (f x)) → ∀ x, minimalPeriod f x ≤ L

private noncomputable def completeRows (Q : Routing (Fin n) p) : Routing (Fin n) p where
  weight x y := Q.weight x y + if y=x then p-∑ j, Q.weight x j else 0
  nonneg x y := add_nonneg (Q.nonneg ..) (by split <;> simp [Q.row_le])
  row_le x := by simp [sum_add_distrib]
  positive := Q.positive
  lt_one := Q.lt_one

private def charge (p : ℝ) (f : Fin n → Fin n) : ℕ → Finset (Fin n) → Fin n → ℝ
  | 0, s, x => if x ∈ s then 0 else 1-p^s.card
  | t+1, s, x => if x ∈ s then p * charge p f t (s.erase x) (f x) else 1-p^s.card

private theorem charge_eq {f g : Fin n → Fin n} (t) (s : Finset (Fin n)) (x)
    (h : ∀ j ∈ s, f j = g j) : charge p f t s x = charge p g t s x := by
  induction t generalizing s x with
  | zero => rfl
  | succ t ih =>
    by_cases hx : x ∈ s
    · simp only [charge,hx,ite_true,h x hx]
      exact congrArg (p * ·) (ih _ _ fun j hj ↦ h j (mem_of_mem_erase hj))
    · simp [charge,hx]

private theorem charge_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Fin n → Fin n) (t s x) :
    0 ≤ charge p f t s x := by
  induction t generalizing s x with
  | zero => simp only [charge]; split <;> simp [pow_le_one₀ hp hp']
  | succ t ih =>
    simp only [charge]; split
    · exact mul_nonneg hp (ih ..)
    · exact sub_nonneg.mpr (pow_le_one₀ hp hp')

private theorem charge_repeat (hp : 0 < p) (hp' : p < 1) (f : Fin n → Fin n)
    (k t : ℕ) (ht : k ≤ t) (s : Finset (Fin n)) (x) (h : f^[k] x ∉ s) :
    p^k-p^s.card ≤ charge p f t s x := by
  induction k generalizing t s x with
  | zero => cases t <;> simp_all [charge]
  | succ k ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    by_cases hx : x ∈ s
    · rw [charge,ite_eq_left hx,← card_erase_add_one hx,pow_succ',pow_succ',← mul_sub]
      exact mul_le_mul_of_nonneg_left (ih t (by omega) _ (f x)
        (fun he ↦ h (mem_of_mem_erase he))) hp.le
    · rw [charge,ite_eq_right hx]
      exact sub_le_sub_right (pow_le_one₀ hp.le hp'.le) _

private theorem charge_period (hp : 0 < p) (hp' : p < 1) (f : Fin n → Fin n) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ n) (x) (hx : f^[k] x = x) :
    p^k-p^n ≤ charge p f (n+1) univ x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := charge_repeat hp hp' f k n (by omega) (univ.erase x) (f x) (by
    rw [← iterate_succ_apply, hx]; simp)
  have hcard : (univ.erase x).card+1 = n := by
    simpa using card_erase_add_one (mem_univ x)
  rw [charge,ite_eq_left (mem_univ x),← show p^((univ.erase x).card+1) = p^n from congrArg (p^·) hcard,pow_succ',pow_succ',← mul_sub]
  exact mul_le_mul_of_nonneg_left hh hp.le

private noncomputable def law (w : Fin n → Fin n → ℝ) (f : Fin n → Fin n) := ∏ x, w x (f x)

private theorem total_law (w : Fin n → Fin n → ℝ) (hw : ∀ x, ∑ y, w x y = 1) :
    ∑ f, law w f = 1 := by
  unfold law
  rw [← Fintype.prod_sum]
  simp [hw]

/-- Exchange a fresh draw with the previously sampled value at x. -/
private def refresh (x : Fin n) : (Fin n × (Fin n → Fin n)) ≃ (Fin n × (Fin n → Fin n)) :=
  Involutive.toPerm (fun z : Fin n × (Fin n → Fin n) ↦ (z.2 x,update z.2 x z.1)) (by
    rintro ⟨j,f⟩
    simp [update_idem])

private theorem average_at (w : Fin n → Fin n → ℝ) (hw : ∀ x, ∑ y, w x y = 1)
    (x : Fin n) (v : (Fin n → Fin n) → Fin n → ℝ)
    (hv : ∀ f j y, v (update f x j) y = v f y) :
    ∑ f, law w f * v f (f x) = ∑ j, w x j * ∑ f, law w f * v f j := by
  let F (z : Fin n × (Fin n → Fin n)) := w x z.1 * (law w z.2 * v z.2 (z.2 x))
  let R (z : Fin n × (Fin n → Fin n)) := w x z.1 * (law w z.2 * v z.2 z.1)
  have he : ∑ z, F z = ∑ z, R z := by
    apply Fintype.sum_equiv (refresh x)
    rintro ⟨j,f⟩
    change w x j * (law w f * v f (f x)) =
      w x (f x) * (law w (update f x j) * v (update f x j) (f x))
    have hw' : ∏ a ∈ univ.erase x, w a (update f x j a) = ∏ a ∈ univ.erase x, w a (f a) :=
      prod_congr rfl fun a ha ↦ by rw [update_of_ne (ne_of_mem_erase ha)]
    simp only [hv,law,← prod_erase_mul _ _ (mem_univ x),hw',update_self]
    ring
  simpa only [F,R,Fintype.sum_prod_type,← mul_sum,← sum_mul,hw,one_mul] using he

private theorem geom_loss (p : ℝ) (k : ℕ) : (1-p)*geom p k = 1-p^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih => rw [geom_succ,pow_succ]; nlinarith only [congrArg (p * ·) ih]

private theorem charge_le_slack (Q : Routing (Fin n) p) (hfull : ∀ x, ∑ y, Q.weight x y = p)
    (t : ℕ) (s : Finset (Fin n)) (x) :
    let w x j := Q.weight x j / p
    ∑ f, law w f * charge p f t s x ≤ geom p s.card - Q.coverage s x := by
  let w x j := Q.weight x j / p
  have hw (x) : ∑ y, w x y = 1 := by simp [w,← sum_div,hfull,Q.positive.ne']
  change ∑ f, law w f * charge p f t s x ≤ _
  induction t generalizing s x with
  | zero =>
    by_cases hx : x ∈ s
    · simpa [charge,hx] using Q.coverage_le s x
    · simp only [charge,ite_eq_right hx,← sum_mul,total_law w hw,one_mul]
      have h := Q.weighted_le x (geom_nonneg Q.positive.le _) (Q.coverage_le s)
      rw [← Q.coverage_of_not_mem hx] at h
      linarith [geom_loss p s.card]
  | succ t ih =>
    by_cases hx : x ∈ s
    · let s' := s.erase x
      have hav := average_at w hw x (fun f j ↦ charge p f t s' j) (fun f j y ↦
        charge_eq _ _ _ fun z hz ↦ update_of_ne (ne_of_mem_erase hz) ..)
      calc
        _ = p * ∑ f, law w f * charge p f t s' (f x) := by
          simp only [charge,ite_eq_left hx,s',mul_left_comm, mul_sum]
        _ = ∑ j, Q.weight x j * ∑ f, law w f * charge p f t s' j := by
          rw [hav,mul_sum]
          apply sum_congr rfl
          intro j _
          rw [← mul_assoc,show p*w x j = Q.weight x j by dsimp [w]; field_simp [Q.positive.ne']]
        _ ≤ ∑ j, Q.weight x j * (geom p s'.card - Q.coverage s' j) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih s' j) (Q.nonneg ..)
        _ = _ := by
          rw [Q.coverage_of_mem hx,← card_erase_add_one hx,geom_succ]
          simp only [s',mul_sub,sum_sub_distrib,← sum_mul,hfull]
          ring
    · simp only [charge,ite_eq_right hx,← sum_mul,total_law w hw,one_mul]
      have h := Q.weighted_le x (geom_nonneg Q.positive.le _) (Q.coverage_le s)
      rw [← Q.coverage_of_not_mem hx] at h
      linarith [geom_loss p s.card]

private theorem has_periodic (f : Fin n → Fin n) (z : Fin n) : ∃ x, x ∈ periodicPts f := by
  obtain ⟨m,k,he,hne⟩ : ∃ m k, f^[m] z = f^[k] z ∧ m ≠ k := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] z)
  have aux (a b : ℕ) (hab : a < b) (hh : f^[a] z = f^[b] z) : f^[a] z ∈ periodicPts f := by
    apply mk_mem_periodicPts (Nat.sub_pos_of_lt hab)
    change f^[b-a] (f^[a] z) = f^[a] z
    rw [← iterate_add_apply,Nat.sub_add_cancel hab.le]
    exact hh.symm
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,aux m k h he⟩
  · exact ⟨_,aux k m h he.symm⟩

private theorem mean_le_of_charge (Q : Routing (Fin n) p) {G : Network n}
    (hn : 0 < n) (hG : ∀ x y, 0 < Q.weight x y → G x y) {d : ℝ}
    (hcharge : ∀ f : Fin n → Fin n, (∀ x, f x = x ∨ G x (f x)) →
      d ≤ ∑ x, charge p f (n+1) univ x) : Q.meanExposure ≤ threshold n p - d/n := by
  classical
  let B := completeRows Q
  have hfull (x) : ∑ j, B.weight x j = p := by simp [B,completeRows,sum_add_distrib]
  let w x j := B.weight x j / p
  have hw (x) : ∑ j, w x j = 1 := by simp [w,← sum_div,hfull,Q.positive.ne']
  have hnon (f) : 0 ≤ law w f := prod_nonneg fun _ _ ↦ div_nonneg (B.nonneg ..) Q.positive.le
  let penalty (f : Fin n → Fin n) (x : Fin n) := charge p f (n+1) univ x
  have lower (f) : law w f * d ≤ law w f * ∑ x, penalty f x := by
    rcases (hnon f).eq_or_lt with hz|hz
    · simp [← hz]
    have hedge x : f x = x ∨ G x (f x) := by
      by_cases he : f x = x
      · exact Or.inl he
      apply Or.inr (hG x _ ?_)
      by_contra! h
      have zero := (Q.nonneg x (f x)).antisymm h
      have : law w f = 0 := prod_eq_zero (mem_univ x) (by simp [w,B,completeRows,he,← zero])
      linarith
    exact mul_le_mul_of_nonneg_left (hcharge f hedge) hz.le
  have av := sum_le_sum (s := univ) fun f _ ↦ lower f
  simp only [← sum_mul,total_law w hw,one_mul,mul_sum] at av
  rw [sum_comm] at av
  have upper := av.trans (sum_le_sum fun x (_ : x ∈ univ) ↦ charge_le_slack B hfull (n+1) univ x)
  have hmono (x j) : Q.weight x j ≤ B.weight x j := le_add_of_nonneg_right (by
    split <;> simp [Q.row_le])
  have hh := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := univ) fun i _ ↦
    B.first_hit_mono Q hmono x i
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    geom_eq_threshold_add_one hn] at upper
  change ∑ x, Q.coverage univ x ≤ ∑ x, B.coverage univ x at hh
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [meanExposure,Q.sum_exposure,Fintype.card_fin,div_le_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
  linarith

/-- A circumference bound gives every k-cycle's k roots a discovery deficit
of p^k-p^n. The parameter d can be the minimum of k(p^k-p^n) for 1 ≤ k ≤ L. -/
theorem mean_exposure_le_of_cycle_length (Q : Routing (Fin n) p) {G : Network n}
    (hn : 0 < n) {L : ℕ} (hL : CycleLengthBound G L)
    (hG : ∀ x y, 0 < Q.weight x y → G x y) {d : ℝ}
    (hd : ∀ k : ℕ, 0 < k → k ≤ L → d ≤ k*(p^k-p^n)) :
    Q.meanExposure ≤ threshold n p - d/n := by
  classical
  apply mean_le_of_charge Q hn hG
  intro f hedge
  obtain ⟨x,hx⟩ := has_periodic f ⟨0,hn⟩
  let k := minimalPeriod f x
  have hk : 0 < k := minimalPeriod_pos_of_mem_periodicPts hx
  have hkn : k ≤ n := by simpa [k] using (minimalPeriod_le_card (f := f) (x := x))
  let orb := (range k).image (fun j ↦ f^[j] x)
  have hcard : orb.card = k := by
    rw [Finset.card_image_of_injOn]; exact card_range _
    exact fun a ha b hb he ↦ iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb) he
  calc
    d ≤ k*(p^k-p^n) := hd k hk (hL f hedge x)
    _ = ∑ _ ∈ orb, (p^k-p^n) := by simp [hcard,mul_sub]
    _ ≤ ∑ y ∈ orb, charge p f (n+1) univ y := sum_le_sum fun y hy ↦ by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      apply charge_period Q.positive Q.lt_one f hk hkn
      exact (isPeriodicPt_minimalPeriod f x).apply_iterate j
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦
      charge_nonneg Q.positive.le Q.lt_one.le ..

/-- A period of n on n vertices would give an allowed spanning permutation. -/
theorem cycle_length_bound_of_nonham {G : Network n} (hn : 2 ≤ n) (hG : ¬ ∃ σ, SpanningCycle G σ) :
    CycleLengthBound G (n-1) := by
  intro f hf x
  have hk : minimalPeriod f x ≤ n := by simpa using (minimalPeriod_le_card (f := f) (x := x))
  by_contra! h
  have hkn : minimalPeriod f x = n := by omega
  have hx : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  let e (j : Fin n) := f^[j.val] x
  have he : Injective e := fun j l heq ↦ Fin.ext (iterate_injOn_Iio_minimalPeriod
    (show j.val < minimalPeriod f x by omega) (show l.val < minimalPeriod f x by omega) heq)
  have hall : Surjective e := (Finite.injective_iff_bijective.mp he).2
  have visit (y z : Fin n) : ∃ k, f^[k] y = z := by
    obtain ⟨a,rfl⟩ := hall y
    obtain ⟨b,rfl⟩ := hall z
    refine ⟨b.val + (n-a.val),?_⟩
    dsimp [e]
    rw [iterate_add_apply]
    apply congrArg (f^[b.val])
    rw [← iterate_add_apply,Nat.sub_add_cancel a.isLt.le]
    exact (congrArg (fun k ↦ f^[k] x) hkn.symm).trans (iterate_minimalPeriod ..)
  have sur : Surjective f := by
    intro y
    obtain ⟨k,hk'⟩ := visit (f y) y
    exact ⟨f^[k] y,(iterate_succ_apply' f k y).symm.trans hk'⟩
  apply hG
  refine ⟨Equiv.ofBijective f sur.bijective_of_finite,fun y ↦ (hf y).resolve_left ?_,visit⟩
  obtain ⟨a,rfl⟩ := hall y
  intro hfix
  have hper := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  change minimalPeriod f (f^[a.val] x) = 1 at hper
  rw [minimalPeriod_apply_iterate hx,hkn] at hper
  omega

/-- Minimum discovery deficit over the possible closed-orbit lengths, averaged over roots. -/
noncomputable def circumferenceGap (n L : ℕ) (p : ℝ) : ℝ :=
  (range (max 1 L)).inf' (nonempty_range_iff.mpr (by omega))
    (fun j ↦ (j+1:ℕ) * (p^(j+1)-p^n)) / n

theorem mean_exposure_le_circumference_gap (Q : Routing (Fin n) p) {G : Network n}
    (hn : 0 < n) {L : ℕ} (hL : CycleLengthBound G L) (hG : ∀ x y, 0 < Q.weight x y → G x y) :
    Q.meanExposure ≤ threshold n p - circumferenceGap n L p := by
  apply Q.mean_exposure_le_of_cycle_length hn hL hG
  rintro (_|j) hj hj'
  · omega
  · exact inf'_le _ (mem_range.mpr (by omega))

/-- The explicit deficit is at least (p^L-p^n)/n when 1 ≤ L ≤ n. -/
theorem circumference_gap_ge {L : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : (p^L-p^n)/n ≤ circumferenceGap n L p := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply le_inf' _ _ fun j hj ↦ ?_
  have hj' : j+1 ≤ L := by have := mem_range.mp hj; omega
  have hpow := pow_le_pow_of_le_one hp hp' hj'
  have hpos : 0 ≤ p^(j+1)-p^n := sub_nonneg.mpr (pow_le_pow_of_le_one hp hp' (hj'.trans hLn))
  exact (sub_le_sub_right hpow _).trans (le_mul_of_one_le_left hpos (by exact_mod_cast Nat.le_add_left 1 j))

/-- At four vertices and budget one half the analytic guarantee is 3/64. -/
theorem four_circumference_gap : circumferenceGap 4 3 (1/2) = 3/64 := by
  have eqs : range 3 = {0,1,2} := by decide
  norm_num [circumferenceGap,eqs,inf'_insert,inf'_singleton]

private theorem charge_collision (Q : Routing (Fin n) p) (f : Fin n → Fin n)
    (k t : ℕ) (ht : k ≤ t) (s : Finset (Fin n)) (x : Fin n) {j : ℕ} (hj : j < k)
    (he : f^[k] x = f^[j] x) : p^k-p^s.card ≤ charge p f t s x := by
  induction k generalizing t s x j with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    by_cases hx : x ∈ s
    · rw [charge, ite_eq_left hx, ← card_erase_add_one hx, pow_succ', pow_succ', ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ Q.positive.le
      cases j with
      | zero =>
        apply charge_repeat Q.positive Q.lt_one _ _ _ (by omega)
        rw [← iterate_succ_apply, he, iterate_zero_apply]
        exact notMem_erase _ _
      | succ j =>
        apply ih _ (by omega) _ _ (by omega : j < k)
        simpa only [iterate_succ_apply] using he
    · rw [charge, ite_eq_right hx]
      exact sub_le_sub_right (pow_le_one₀ Q.positive.le Q.lt_one.le) _

open Classical in
private noncomputable def orbitSet (f : Fin n → Fin n) (x : Fin n) :=
  univ.filter fun y ↦ ∃ k : ℕ, f^[k] x = y

private theorem mem_orbit {f : Fin n → Fin n} {x y : Fin n} :
    y ∈ orbitSet f x ↔ ∃ k : ℕ, f^[k] x = y := by classical simp [orbitSet]

private theorem orbit_child (f : Fin n → Fin n) (x : Fin n) :
    orbitSet f x = insert x (orbitSet f (f x)) := by
  ext y
  rw [mem_insert, mem_orbit, mem_orbit]
  constructor
  · rintro ⟨_|k,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k,(iterate_succ_apply f k x).symm⟩
  · rintro (rfl|⟨k,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨k+1,iterate_succ_apply f k x⟩

private theorem orbit_card_lower (f : Fin n → Fin n) {L j : ℕ}
    (hper : ∀ x, minimalPeriod f x ≤ L) (hL : L ≤ j) (hjn : j ≤ n) :
    j ≤ (univ.filter fun x ↦ (orbitSet f x).card ≤ j).card := by
  classical
  by_cases all : ∀ x, (orbitSet f x).card ≤ j
  · simpa [all] using hjn
  push Not at all
  obtain ⟨b,hb⟩ := all
  let bad := univ.filter fun x ↦ j < (orbitSet f x).card
  obtain ⟨x,hx,hmin⟩ := exists_min_image bad (fun z ↦ (orbitSet f z).card)
    ⟨b,by simpa [bad] using hb⟩
  have hbig : j < (orbitSet f x).card := (mem_filter.mp hx).2
  have hn : x ∉ orbitSet f (f x) := by
    intro h
    obtain ⟨k,hk⟩ := mem_orbit.mp h
    have hperiod : x ∈ periodicPts f := mk_mem_periodicPts (Nat.succ_pos k)
      (show f^[k+1] x = x by rwa [iterate_succ_apply])
    have hs : orbitSet f x ⊆ (range (minimalPeriod f x)).image (fun d ↦ f^[d] x) := by
      intro y hy
      obtain ⟨d,rfl⟩ := mem_orbit.mp hy
      exact mem_image.mpr ⟨d % minimalPeriod f x,mem_range.mpr
        (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hperiod)),iterate_mod_minimalPeriod_eq⟩
    exact hbig.not_ge (((card_le_card hs).trans card_image_le).trans
      (by simpa using (hper x).trans hL))
  have hsize := congrArg Finset.card (orbit_child f x)
  rw [card_insert_of_notMem hn] at hsize
  have hs : (orbitSet f (f x)).card = j := by
    by_contra! hne
    have hbad : f x ∈ bad := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := hmin _ hbad
    omega
  rw [← hs]
  apply card_le_card
  intro y hy
  obtain ⟨k,rfl⟩ := mem_orbit.mp hy
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  apply card_le_card
  intro z hz
  obtain ⟨d,rfl⟩ := mem_orbit.mp hz
  exact mem_orbit.mpr ⟨d+k, iterate_add_apply ..⟩

/-- The sorted forward-orbit sizes charge every discovery after the first repeat.
This improves the cycle-only penalty while depending only on n, L and p. -/
theorem mean_exposure_le_orbit_gap (Q : Routing (Fin n) p) {G : Network n}
    (hn : 0 < n) {L : ℕ} (hL : CycleLengthBound G L) (hG : ∀ x j, 0 < Q.weight x j → G x j) :
    Q.meanExposure ≤ threshold n p - (∑ j ∈ Ico L n, j*(p^j-p^(j+1))) / n := by
  classical
  apply mean_le_of_charge Q hn hG
  intro f hf
  let r (x) := (orbitSet f x).card
  let w (j : ℕ) := p^j-p^(j+1)
  have hw (j) : 0 ≤ w j := sub_nonneg.mpr (pow_le_pow_of_le_one Q.positive.le Q.lt_one.le (Nat.le_succ j))
  have hr (x) : r x ≤ n := by simpa [r] using (card_le_univ (orbitSet f x))
  have pen (x) : p^(r x)-p^n ≤ charge p f (n+1) univ x := by
    obtain ⟨a,ha,b,hb,hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (r x + 1)) (t := orbitSet f x) (f := fun k ↦ f^[k] x)
      (by simp [r]) (fun k _ ↦ mem_orbit.mpr ⟨k,rfl⟩)
    have haux (a b : ℕ) (ha : a < b) (hb : b ∈ range (r x+1)) (he : f^[b] x = f^[a] x) :
        p^(r x)-p^n ≤ charge p f (n+1) univ x := by
      have hb' : b ≤ r x := by simpa [Nat.lt_succ_iff] using mem_range.mp hb
      have hcharge := charge_collision Q f b (n+1) (by have := hr x; omega) univ x ha he
      simp only [card_univ,Fintype.card_fin] at hcharge
      exact (sub_le_sub_right (pow_le_pow_of_le_one Q.positive.le Q.lt_one.le hb') _).trans hcharge
    rcases lt_or_gt_of_ne hab with h|h
    · exact haux a b h hb he.symm
    · exact haux b a h ha he
  have telescope (a b : ℕ) (hab : a ≤ b) : ∑ j ∈ Ico a b, w j = p^a-p^b := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih => rw [sum_Ico_succ_top hab,ih]; dsimp [w]; ring
  calc
    _ ≤ ∑ j ∈ Ico L n, ∑ x : Fin n, if r x ≤ j then w j else 0 := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have count := orbit_card_lower f (hL f hf) (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (hw j)
    _ = _ := sum_comm
    _ ≤ ∑ x, (p^(r x)-p^n) := by
      apply sum_le_sum
      intro x _
      rw [← telescope _ _ (hr x), ← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_Ico.mpr
        ⟨(mem_filter.mp hj).2,(mem_Ico.mp (mem_filter.mp hj).1).2⟩) (fun j _ _ ↦ hw j)
    _ ≤ _ := sum_le_sum fun x _ ↦ pen x

end ProgramEquilibrium.Routing
