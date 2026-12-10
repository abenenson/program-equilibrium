module

public import ProgramEquilibrium.AdaptiveCurvature

/-! # Asymmetric monotone benefits and individual call budgets

A beneficiary can value the identities of any subset of contributors. The sharp
region of sustainable cost vectors is attained by graph-supported copy routings.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset Filter
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- Independent missing indicators are ordered coordinatewise for every monotone set loss. -/
theorem missing_mean_mono_rates {V : Type*} [DecidableEq V] (xs : List V) {q r : V → ℝ}
    (hq : ∀ x, q x ∈ Set.Icc 0 1) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hle : q ≤ r)
    {l : Finset V → ℝ} (hl : Monotone l) : missingMean q xs l ≤ missingMean r xs l := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    have hi : Monotone (fun s : Finset V ↦ l (insert x s)) :=
      fun _ _ h ↦ hl (insert_subset_insert x h)
    have hshift := missing_mean_mono hr xs (f := l) (g := fun s ↦ l (insert x s))
      (fun s ↦ hl (subset_insert x s))
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih hl) (sub_nonneg.mpr (hq x).2))
      (mul_le_mul_of_nonneg_left (ih hi) (hq x).1)).trans
    change _ ≤ (1-r x)*missingMean r xs l + r x*missingMean r xs _
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hle x)) (sub_nonneg.mpr hshift)]

/-- A player's payoff relative to its full benefit, with an identity-dependent loss
on the set of missing contributors and an individual cost of contributing. -/
noncomputable def setPayoff (M : Profile G) (loss : Fin n → Finset (Fin n) → ℝ)
    (cost : Fin n → ℝ) (i : Fin n) :=
  -missingMean (missingProb M) univ.toList (loss i) - cost i * (mass M i true).toReal

/-- Cooperation and Nash for independent root experiments under individual expected
direct-call caps. Each player's benefit can depend on the entire contributor set. -/
def SetSustains (P : Profile G) (cap cost : Fin n → ℝ) (loss : Fin n → Finset (Fin n) → ℝ) :=
  let M := openProfile P
  (∀ x, ∑ j, directCalls M x j ≤ ENNReal.ofReal (cap x)) ∧ Cooperates M ∧
    ∀ i (d : Program (OpenCalls n) i), setPayoff (replace M i d) loss cost i ≤ setPayoff M loss cost i

private theorem set_payoff_iff {M : Profile G} (hc : Cooperates M) (loss : Fin n → Finset (Fin n) → ℝ)
    (hz : ∀ i, loss i ∅ = 0) (cost : Fin n → ℝ) (i : Fin n) (d : Program G i) :
    setPayoff (replace M i d) loss cost i ≤ setPayoff M loss cost i ↔
      cost i * missingProb (replace M i d) i ≤
        missingMean (missingProb (replace M i d)) univ.toList (loss i) := by
  have he : missingProb M = fun _ ↦ 0 := funext fun x ↦ by simp [missingProb, hc x]
  simp only [setPayoff, he, missing_mean_zero, hz, hc i, ENNReal.toReal_one, mul_one, missingProb]
  constructor <;> intro h <;> linarith

private theorem set_test_iff {M : Profile G} (hc : Cooperates M)
    (loss : Fin n → Finset (Fin n) → ℝ) (hl : ∀ i, Monotone (loss i)) (hz : ∀ i, loss i ∅ = 0)
    (cost : Fin n → ℝ) :
    (∀ i (d : Program G i), setPayoff (replace M i d) loss cost i ≤ setPayoff M loss cost i) ↔
      ∀ i q (hq : q ∈ Set.Icc 0 1),
        cost i*q ≤ missingMean (fun x ↦ oracleLoss M i x q hq.2) univ.toList (loss i) := by
  simp_rw [set_payoff_iff hc loss hz cost]
  constructor
  · intro h i q hq
    have hi := h i (bernoulliDefect G i q hq.2)
    have own : missingProb (replace M i (bernoulliDefect G i q hq.2)) i = q := by
      simp [missingProb, mass_bernoulli_defect M i hq]
    rw [own] at hi
    exact hi
  · intro h i d
    let R := replace M i d
    let q := missingProb R i
    have hq := missing_prob_mem R i
    let B := replace M i (bernoulliDefect G i q hq.2)
    apply (h i q hq).trans
    exact missing_mean_mono_rates _ (missing_prob_mem B) (missing_prob_mem R)
      (fun x ↦ sub_le_sub_left ((bernoulli_dominates M i d).2 x) 1) (hl i)

/-- A supported routing within the individual call caps sustains the cost vector under copying
exactly when its first-hit losses cover each player's cost saving at every defection rate. -/
theorem set_copy_iff {p : ℝ} (A : Routing (Fin n) p) (hg : ∀ x j, 0 < A.weight x j → G x j)
    (cap cost : Fin n → ℝ) (ha : ∀ x, ∑ j, A.weight x j ≤ cap x)
    (loss : Fin n → Finset (Fin n) → ℝ) (hl : ∀ i, Monotone (loss i)) (hz : ∀ i, loss i ∅ = 0) :
    SetSustains (policyProgram (A.copyPolicy G)) cap cost loss ↔
      ∀ i q, q ∈ Set.Icc (0:ℝ) 1 →
        cost i*q ≤ missingMean (fun x ↦ q*A.firstHit x i) univ.toList (loss i) := by
  let S := A.copyPolicy G
  have hc := A.cooperates_copy_policy hg
  have hcap (x) : ∑ j, directCalls (install S) x j ≤ ENNReal.ofReal (cap x) := by
    simp only [direct_calls_install, S, A.route_copy_policy hg, ← ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ A.nonneg x j)]
    exact ENNReal.ofReal_le_ofReal (ha x)
  simp only [SetSustains, open_policy_program]
  rw [and_iff_right hcap, and_iff_right hc, set_test_iff hc loss hl hz cost]
  change (∀ i q (hq : q ∈ Set.Icc 0 1), cost i*q ≤
    missingMean (fun x ↦ oracleLoss (install S) i x q hq.2) univ.toList (loss i)) ↔ _
  have he (i : Fin n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
      (fun x ↦ oracleLoss (install S) i x q hq.2) = fun x ↦ q*A.firstHit x i := by
    funext x
    rw [oracleLoss, missing_prob_bernoulli S A.positive A.lt_one (A.budget_copy_policy hg) hc i x hq,
      A.copy_routing_copy_policy hg]
  exact forall_congr' fun i ↦ forall_congr' fun q ↦ forall_congr' fun hq ↦ by rw [he i q hq]

/-- With player-specific caps and arbitrary monotone set losses, the exact feasible
cost vectors are given by first-hit thinning. Every feasible matrix has a one-call
copy implementation; the common p is only an envelope for the individual caps. -/
theorem asymmetric_set_prices {p : ℝ} (hp : 0 < p) (hp' : p < 1) (cap cost : Fin n → ℝ)
    (hcap : ∀ x, 0 ≤ cap x ∧ cap x ≤ p) (loss : Fin n → Finset (Fin n) → ℝ)
    (hl : ∀ i, Monotone (loss i)) (hz : ∀ i, loss i ∅ = 0) :
    (∃ P : Profile G, SetSustains P cap cost loss) ↔
      ∃ A : Routing (Fin n) p, (∀ x j, 0 < A.weight x j → G x j) ∧
        (∀ x, ∑ j, A.weight x j ≤ cap x) ∧
        ∀ i q, q ∈ Set.Icc (0:ℝ) 1 →
          cost i*q ≤ missingMean (fun x ↦ q*A.firstHit x i) univ.toList (loss i) := by
  constructor
  · rintro ⟨P, hrow, hc, hN⟩
    let M := openProfile P
    have h : ExpectedBudget M p := fun x ↦
      (hrow x).trans (ENNReal.ofReal_le_ofReal (hcap x).2)
    let A := expectedRouting M hp hp' h
    refine ⟨A, expected_routing_supported P hp hp' h, ?_, ?_⟩
    · intro x
      change ∑ j, (directCalls M x j).toReal ≤ cap x
      rw [← ENNReal.toReal_sum fun j _ ↦ h.finite x j]
      simpa only [ENNReal.toReal_ofReal (hcap x).1] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow x)
    · intro i q hq
      let d := bernoulliDefect (OpenCalls n) i q hq.2
      let R := replace M i d
      apply ((set_test_iff hc loss hl hz cost).mp hN i q hq).trans
      have own : missingProb R i = q := by simp [R, d, missingProb, mass_bernoulli_defect M i hq]
      apply missing_mean_mono_rates _ (missing_prob_mem R) _ _ (hl i)
      · exact fun x ↦ ⟨mul_nonneg hq.1 (A.first_hit_mem x i).1,
          (mul_le_of_le_one_left (A.first_hit_mem x i).1 hq.2).trans (A.first_hit_mem x i).2⟩
      · exact fun x ↦ (adaptive_loss_le_scaled_hit M i d hp hp' h hc x).trans_eq
          (congrArg (· * _) own)
  · rintro ⟨A, hg, ha, ht⟩
    exact ⟨policyProgram (A.copyPolicy G), (set_copy_iff A hg cap cost ha loss hl hz).mpr ht⟩

private theorem set_derivative {V : Type*} [DecidableEq V] (xs : List V)
    (h : V → ℝ) (l : Finset V → ℝ) :
    HasDerivAt (fun s ↦ missingMean (fun x ↦ s*h x) xs l)
      ((xs.map fun x ↦ h x*(l {x}-l ∅)).sum) 0 := by
  induction xs generalizing l with
  | nil => exact hasDerivAt_const .. 
  | cons x xs ih =>
    have hd := (hasDerivAt_id (0:ℝ)).mul_const (h x)
    have hm := (((hasDerivAt_const 0 (1:ℝ)).sub hd).mul (ih l)).add
      (hd.mul (ih (fun s ↦ l (insert x s))))
    convert hm using 1
    · rfl
    · simp [missing_mean_zero]; ring

private theorem singleton_lower {V : Type*} [DecidableEq V] {q : V → ℝ}
    (hq : ∀ x, q x ∈ Set.Icc 0 1) (xs : List V) {l : Finset V → ℝ} (hl : Monotone l)
    (hz : l ∅ = 0) {j : V} (hj : j ∈ xs) : q j*l {j} ≤ missingMean q xs l := by
  induction xs with
  | nil => simp at hj
  | cons x xs ih =>
    have hshift := missing_mean_mono hq xs (f := l) (g := fun s ↦ l (insert x s))
      (fun s ↦ hl (subset_insert x s))
    rcases List.mem_cons.mp hj with rfl|ht
    · have h₀ := missing_mean_mono hq xs (f := fun _ ↦ l ∅) (g := l)
        (fun s ↦ hl (empty_subset s))
      have h₁ := missing_mean_mono hq xs (f := fun _ ↦ l {j}) (g := fun s ↦ l (insert j s))
        (fun s ↦ hl (singleton_subset_iff.mpr (mem_insert_self j s)))
      rw [missing_mean_const, hz] at h₀
      rw [missing_mean_const] at h₁
      exact (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (hq j).2) h₀)).trans'
        (mul_le_mul_of_nonneg_left h₁ (hq j).1)
    · apply (ih ht).trans
      change _ ≤ (1-q x)*_ + q x*_
      nlinarith only [mul_nonneg (hq x).1 (sub_nonneg.mpr hshift)]

/-- A column supports some strictly positive price exactly when a voter with
positive first hit is individually pivotal at full cooperation. -/
theorem positive_set_column_iff {V : Type*} [DecidableEq V] (xs : List V)
    (h : V → ℝ) (hh : ∀ x, h x ∈ Set.Icc 0 1) (l : Finset V → ℝ)
    (hl : Monotone l) (hz : l ∅ = 0) :
    (∃ r > 0, ∀ s ∈ Set.Icc (0:ℝ) 1,
      r*s ≤ missingMean (fun x ↦ s*h x) xs l) ↔ ∃ x ∈ xs, 0 < h x ∧ 0 < l {x} := by
  constructor
  · rintro ⟨r,hr,ht⟩
    by_contra! hn
    have hz' : (xs.map fun x ↦ h x*(l {x}-l ∅)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      rcases (hh x).1.eq_or_lt with he|he
      · simp [← he]
      · have h0 := (hn x hx he).antisymm (hz ▸ hl (empty_subset {x}))
        simp [h0,hz]
    have hd := (set_derivative xs h l).tendsto_slope_zero_right
    have hbound : r ≤ (xs.map fun x ↦ h x*(l {x}-l ∅)).sum := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hd
      filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0)),
        (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with s hs hs'
      have hspos : 0 < s := hs
      simp only [zero_add, zero_mul, missing_mean_zero, hz, sub_zero, smul_eq_mul]
      simpa only [← div_eq_inv_mul] using (le_div_iff₀ hspos).mpr (ht s ⟨hspos.le,hs'.le⟩)
    linarith
  · rintro ⟨x,hx,hp,hs⟩
    refine ⟨h x*l {x}, mul_pos hp hs, fun s hmem ↦ ?_⟩
    have hm (j) : s*h j ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hmem.1 (hh j).1,
      (mul_le_of_le_one_left (hh j).1 hmem.2).trans (hh j).2⟩
    exact (by ring : h x*l {x}*s = (s*h x)*l {x}).le.trans (singleton_lower hm xs hl hz hx)

/-- A first hit is positive exactly on the reflexive transitive closure of
positive-weight arcs. Initial observation accounts for the empty path. -/
theorem Routing.first_hit_pos_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (Q : Routing V p) (x i : V) :
    0 < Q.firstHit x i ↔ Relation.ReflTransGen (fun j k ↦ 0 < Q.weight j k) x i := by
  constructor
  · contrapose!
    intro hn
    have hz (t : ℕ) (y : V) (hy : ¬Relation.ReflTransGen (fun j k ↦ 0 < Q.weight j k) y i) :
        (Q.hitStep i)^[t] 0 y = 0 := by
      induction t generalizing y with
      | zero => rfl
      | succ t ih =>
        have hne : y ≠ i := fun h ↦ hy (h ▸ Relation.ReflTransGen.refl)
        rw [Function.iterate_succ_apply', hitStep, ite_eq_right hne]
        apply sum_eq_zero
        intro j _
        rcases (Q.nonneg y j).eq_or_lt with h|h
        · rw [← h, zero_mul]
        · rw [ih j (fun hji ↦ hy (hji.head h)), mul_zero]
    have ht := (tendsto_pi_nhds.mp (Q.tendsto_hit_step_iterate i)) x
    simp only [hz _ x hn] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds).le
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => simp
    | @head x y hxy _ ih =>
      by_cases hx : x=i
      · simp [hx]
      · rw [Q.first_hit_of_ne hx]
        exact (mul_pos hxy ih).trans_le (single_le_sum
          (fun j _ ↦ mul_nonneg (Q.nonneg x j) (Q.first_hit_mem j i).1) (mem_univ y))

/-- A common positive price is sustainable exactly when every beneficiary has an
individually pivotal voter that can reach it through callers with positive budgets. -/
theorem positive_set_price_iff [Nonempty (Fin n)] {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (cap : Fin n → ℝ) (hcap : ∀ x, 0 ≤ cap x ∧ cap x ≤ p)
    (loss : Fin n → Finset (Fin n) → ℝ) (hl : ∀ i, Monotone (loss i)) (hz : ∀ i, loss i ∅ = 0) :
    (∃ r > 0, ∃ P : Profile G, SetSustains P cap (fun _ ↦ r) loss) ↔
      ∀ i, ∃ x, 0 < loss i {x} ∧ Relation.ReflTransGen (fun j k ↦ 0 < cap j ∧ G j k) x i := by
  classical
  constructor
  · rintro ⟨r,hr,hP⟩ i
    obtain ⟨A,hG,ha,ht⟩ := (asymmetric_set_prices hp hp' cap _ hcap loss hl hz).mp hP
    obtain ⟨x,_,hh,hlx⟩ := (positive_set_column_iff univ.toList _ (fun x ↦ A.first_hit_mem x i)
      (loss i) (hl i) (hz i)).mp ⟨r,hr,ht i⟩
    refine ⟨x,hlx,Relation.ReflTransGen.mono (fun j k hjk ↦ ?_) x i ((A.first_hit_pos_iff_reachable x i).mp hh)⟩
    exact ⟨hjk.trans_le ((single_le_sum (fun k _ ↦ A.nonneg j k) (mem_univ k)).trans (ha j)),
      hG j k hjk⟩
  · intro h
    have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos_iff_nonempty.mpr ‹Nonempty (Fin n)›)
    let w (x j : Fin n) : ℝ := if G x j then cap x/n else 0
    have hw (x j) : 0 ≤ w x j := by dsimp [w]; split <;> first | positivity | exact div_nonneg (hcap x).1 hn.le
    have ha (x) : ∑ j, w x j ≤ cap x := calc
      _ ≤ ∑ _ : Fin n, cap x / n := sum_le_sum fun j _ ↦ by
        dsimp [w]; split <;> first | rfl | exact div_nonneg (hcap x).1 hn.le
      _ = cap x := by simp [mul_div_cancel₀ _ hn.ne']
    let A : Routing (Fin n) p := ⟨w, hw, fun x ↦ (ha x).trans (hcap x).2, hp, hp'⟩
    have hg (x j) (hh : 0 < w x j) : G x j := by by_contra h'; simp [w,h'] at hh
    have ht (i) : ∃ r > 0, ∀ s ∈ Set.Icc (0:ℝ) 1,
        r*s ≤ missingMean (fun x ↦ s*A.firstHit x i) univ.toList (loss i) := by
      obtain ⟨x,hx,hr⟩ := h i
      apply (positive_set_column_iff _ _ (fun x ↦ A.first_hit_mem x i) _ (hl i) (hz i)).mpr
      refine ⟨x, by simp, (A.first_hit_pos_iff_reachable x i).mpr ?_, hx⟩
      apply Relation.ReflTransGen.mono _ x i hr
      intro j k hjk
      change 0 < w j k
      simpa [w, hjk.2] using div_pos hjk.1 hn
    choose r hr ht' using ht
    refine ⟨univ.inf' univ_nonempty r, (lt_inf'_iff _).mpr (fun i _ ↦ hr i), ?_⟩
    apply (asymmetric_set_prices hp hp' cap _ hcap loss hl hz).mpr
    exact ⟨A,hg,ha, fun i s hs ↦ (mul_le_mul_of_nonneg_right
      (inf'_le r (mem_univ i)) hs.1).trans (ht' i s hs)⟩

end ProgramEquilibrium
