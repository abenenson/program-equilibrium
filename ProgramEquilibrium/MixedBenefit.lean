module

public import ProgramEquilibrium.GraphBenefitPrice
import Mathlib.Tactic.FinCases

/-! # Mixed-curvature benefits on four players

The losses for zero through three failures are 0, 1, 1 and K. The normalized
incentive is quadratic. Its minimizer can be strictly interior.
-/

@[expose] public section
namespace ProgramEquilibrium.MixedBenefit
open Finset Set

def loss (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 | 2 => 1
  | _ => K

theorem loss_mono {K : ℝ} (hK : 1 ≤ K) : Monotone (loss K) := by
  apply monotone_nat_of_le_succ
  rintro (_|_|_|k) <;> simp [loss,hK]

private theorem triple (a b d K s : ℝ) :
    thinnedLoss [a,b,d] (loss K) 0 s =
      s*(a+b+d - (a*b+b*d+a*d)*s + K*a*b*d*s^2) := by
  simp [thinnedLoss,countMean,loss]
  ring

private theorem cycle_curve {p : ℝ} (Q : Routing (Fin 4) p) {σ : Equiv.Perm (Fin 4)}
    (hσ : Q.OnCycle σ) (i : Fin 4) (K s : ℝ) :
    thinnedLoss (Q.hitColumn i) (loss K) 0 s =
      s*(p+p^2+p^3 - (p^3+p^4+p^5)*s + K*p^6*s^2) := by
  have order : (range 3).toList.Perm [0,1,2] := by
    rw [show range 3 = (List.range 3).toFinset by ext; simp]
    exact List.toFinset_toList (List.nodup_range (n := 3))
  have col := (Q.hit_column_on_cycle hσ i).trans (order.map (fun k ↦ p^(k+1)))
  calc
    _ = thinnedLoss [p,p^2,p^3] (loss K) 0 s := by
      simpa [thinnedLoss] using count_mean_perm (col.map (s * ·)) (loss K) 0
    _ = _ := by rw [triple]; ring

/-- Every interior rate t is the unique binding positive rate on the half-budget cycle.
The squared difference gives both the exact price and strictness away from t. -/
theorem interior_rate {t : ℝ} (ht : 0 < t) (ht' : t < 1) (Q : Routing (Fin 4) (1/2))
    {σ : Equiv.Perm (Fin 4)} (hσ : Q.OnCycle σ) (i : Fin 4) {s : ℝ} (hs : 0 < s) :
    Monotone (loss (7/t)) ∧
      thinnedLoss (Q.hitColumn i) (loss (7/t)) 0 s / s =
        7/8 - 7*t/64 + 7/(64*t)*(s-t)^2 := by
  refine ⟨loss_mono ((le_div_iff₀ ht).mpr (by linarith)),?_⟩
  rw [cycle_curve Q hσ]
  field_simp
  ring

/-- At t = 1/2 the worst ratio is exactly 105/128 for every cycle column. -/
theorem half_rate_price (Q : Routing (Fin 4) (1/2)) {σ : Equiv.Perm (Fin 4)}
    (hσ : Q.OnCycle σ) (i : Fin 4) : leastRate (Q.hitColumn i) (loss 14) = 105/128 := by
  have curve := cycle_curve Q hσ i 14
  apply le_antisymm
  · have ht := (le_least_rate_iff (Q.hitColumn i) (loss 14) rfl _).mp le_rfl (1/2) ⟨by norm_num,by norm_num⟩
    rw [curve] at ht
    linarith
  · apply (le_least_rate_iff (Q.hitColumn i) (loss 14) rfl _).mpr
    intro s hs
    rw [curve]
    nlinarith only [mul_nonneg hs.1 (sq_nonneg (s-1/2))]

/-- On the graph consisting solely of the spanning four-cycle, the intermediate-rate
price is the exact optimum even for adaptive programs. -/
theorem half_rate_graph_price (σ : Equiv.Perm (Fin 4))
    (hσ : SpanningCycle (fun x j ↦ j = σ x) σ) {b c : ℝ} (hb : 0 < b) :
    (∃ P : Profile (fun x j ↦ j = σ x), AdaptiveBenefit P otherVoters (loss 14) (1/2) b c) ↔
      c/b ≤ 105/128 := by
  let G : Network 4 := fun x j ↦ j = σ x
  let Q : Routing (Fin 4) (1/2) := {
    weight := fun x j ↦ if j = σ x then 1/2 else 0
    nonneg := fun _ _ ↦ by split <;> norm_num
    row_le := fun _ ↦ by simp
    positive := by norm_num
    lt_one := by norm_num }
  have hcy : Q.OnCycle σ := ⟨((spanning_cycle_iff σ).mp hσ).2,fun _ _ ↦ rfl⟩
  have hG (x j) (hh : 0 < Q.weight x j) : G x j := by
    by_contra h
    simp [Q,show j ≠ σ x from h] at hh
  constructor
  · rintro ⟨P,h⟩
    let A := expectedRouting (openProfile P) Q.positive Q.lt_one h.1
    have dom (x j) : A.weight x j ≤ Q.weight x j := by
      by_cases he : j = σ x
      · simpa [Q,he] using (single_le_sum (fun y _ ↦ A.nonneg x y) (mem_univ j)).trans (A.row_le x)
      · simp only [Q,ite_eq_right he]
        exact le_of_not_gt (fun ha ↦ he (expected_routing_supported P Q.positive Q.lt_one h.1 x j ha))
    have hs : (1/2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,by norm_num⟩
    have ht := h.thinning Q.positive Q.lt_one hb (loss_mono (by norm_num)) 0 hs
    have hm := count_mean_mono_prob (otherVoters (0 : Fin 4)) (q := fun x ↦ 1/2*A.firstHit x 0)
      (r := fun x ↦ 1/2*Q.firstHit x 0) (k := 0) (l := loss 14)
      (fun x _ ↦ mul_nonneg hs.1 (A.first_hit_mem ..).1)
      (fun x _ ↦ (mul_le_of_le_one_left (Q.first_hit_mem ..).1 hs.2).trans (Q.first_hit_mem ..).2)
      (fun x _ ↦ mul_le_mul_of_nonneg_left (Q.first_hit_mono A dom x 0) hs.1)
      (fun j _ _ ↦ loss_mono (by norm_num) (Nat.le_succ j))
    have hc := cycle_curve Q hcy 0 14 (1/2)
    simp only [thinnedLoss,Routing.hitColumn,List.map_map,Function.comp_def] at ht hc
    linarith only [ht.trans (hm.trans_eq hc)]
  · intro ht
    refine ⟨policyProgram (Q.copyPolicy G),(adaptive_benefit_policy_program_iff _).mpr ?_⟩
    apply (sustains_benefit_iff_thinning _ Q.positive Q.lt_one (Q.budget_copy_policy hG)
      (Q.cooperates_copy_policy hG) hb (loss_mono (by norm_num))).mpr
    rw [Q.copy_routing_copy_policy hG]
    exact fun i ↦ (le_least_rate_iff _ (loss 14) rfl _).mp (ht.trans_eq (half_rate_price Q hcy i).symm)

/-- Equal-budget split routing on the complete loopless graph, with two cyclic offsets. -/
noncomputable def split : Routing (Fin 4) (1/10) where
  weight x j := if j = x+1 then 99/1000 else if j = x+2 then 1/1000 else 0
  nonneg x j := by split_ifs <;> norm_num
  row_le x := by fin_cases x <;> norm_num [Fin.sum_univ_four]
  positive := by norm_num
  lt_one := by norm_num

private def num (d : Fin 4) : ℕ := ![10100901,1000001,109101,11801] d

private theorem split_hit (x i : Fin 4) : split.firstHit x i = num (i-x)/10100901 := by
  let h (y : Fin 4) : ℝ := num (i-y)/10100901
  have fixed := split.first_hit_unique i h (by
    funext y
    fin_cases i <;> fin_cases y <;> norm_num [Routing.hitStep,split,h,num,Fin.sum_univ_four])
  exact (congrFun fixed x).symm

private theorem split_curve (i : Fin 4) (s : ℝ) : thinnedLoss (split.hitColumn i) (loss 555) 0 s =
    thinnedLoss [1000001/10100901,109101/10100901,11801/10100901] (loss 555) 0 s := by
  let xs : List (Fin 4) := [i-1,i-2,i-3]
  have hn : xs.Nodup := by fin_cases i <;> decide
  have he : univ.erase i = xs.toFinset := by fin_cases i <;> decide
  have hperm : (otherVoters i).Perm xs := by
    rw [otherVoters,he]
    exact List.toFinset_toList hn
  have hits := hperm.map (fun x ↦ split.firstHit x i)
  have vals : xs.map (fun x ↦ split.firstHit x i) =
      [1000001/10100901,109101/10100901,11801/10100901] := by
    fin_cases i <;> norm_num [xs,split_hit,num]
  exact count_mean_perm ((vals ▸ hits).map (s * ·)) _ _

/-- Certified sustainable cost-to-benefit ratio of the two-offset copy routing. -/
noncomputable abbrev splitRatio : ℝ := 3188896141949480289627851/28870949358194685494198220

/-- One common monotone benefit and equal row budgets: a feasible split copy policy
sustains a strictly higher positive ratio than every full-budget spanning copy cycle. -/
theorem split_beats_cycles :
    SustainsBenefit (split.copyPolicy (fun x j ↦ x ≠ j)) otherVoters (loss 555) (1/10) 1 splitRatio ∧
    ∀ (Q : Routing (Fin 4) (1/10)) (σ : Equiv.Perm (Fin 4)), Q.OnCycle σ →
      ∀ i, leastRate (Q.hitColumn i) (loss 555) = 22089/200000 ∧
        leastRate (Q.hitColumn i) (loss 555) < splitRatio := by
  let G : Network 4 := fun x j ↦ x ≠ j
  have he (x j) : 0 < split.weight x j → G x j := by
    fin_cases x <;> fin_cases j <;> norm_num [split,G]
  constructor
  · apply (sustains_benefit_iff_thinning _ (by norm_num) (by norm_num) (split.budget_copy_policy he)
      (split.cooperates_copy_policy he) (by norm_num) (loss_mono (by norm_num))).mpr
    rw [split.copy_routing_copy_policy he]
    intro i s hs
    rw [split_curve,triple]
    rw [div_one]
    apply mul_le_mul_of_nonneg_right _ hs.1 |>.trans_eq (mul_comm _ _)
    -- The quadratic is minimized at the exact stationary point.
    let a : ℝ := 1000001/10100901
    let b : ℝ := 109101/10100901
    let d : ℝ := 11801/10100901
    have cert := sq_nonneg (s - (a*b+b*d+a*d)/(1110*a*b*d))
    dsimp [a,b,d] at cert
    nlinarith only [cert]
  · intro Q σ hσ i
    have curve := cycle_curve Q hσ i 555
    have price : leastRate (Q.hitColumn i) (loss 555) = 22089/200000 := by
      apply le_antisymm
      · have ht := (le_least_rate_iff (Q.hitColumn i) (loss 555) rfl _).mp le_rfl 1
          ⟨zero_le_one,le_rfl⟩
        rw [curve] at ht
        linarith
      · apply (le_least_rate_iff (Q.hitColumn i) (loss 555) rfl _).mpr
        intro s hs
        rw [curve]
        nlinarith only [mul_nonneg hs.1 (sq_nonneg (s-1))]
    exact ⟨price, lt_of_eq_of_lt price (by norm_num)⟩

private def units (f : Fin 4 → Fin 4) (x i : Fin 4) : ℤ :=
  if x=i then 1000 else if f x=i then 100 else if f (f x)=i then 10
  else if f (f (f x))=i then 1 else 0

private def checkSuccessor (f : Fin 4 → Fin 4) : Prop :=
  (∀ x i, x ≠ i → 10*units f x i = units f (f x) i) ∧
  ∃ i : Fin 4, let a := units f (i+1) i
               let b := units f (i+2) i
               let c := units f (i+3) i
               1000000*(a+b+c) - 1000*(a*b+b*c+a*c) + 555*a*b*c ≤ 110445000

private instance (f : Fin 4 → Fin 4) : Decidable (checkSuccessor f) := by
  unfold checkSuccessor; infer_instance

private theorem successor_check (f : Fin 4 → Fin 4) : checkSuccessor f := by
  have h : ∀ a b c d : Fin 4, checkSuccessor ![a,b,c,d] := by decide +kernel
  have he : f = ![f 0,f 1,f 2,f 3] := by funext i; fin_cases i <;> rfl
  exact he ▸ h _ _ _ _

/-- Even a sub-budget, single-successor routing loses to the exhibited split.
The tested column already binds against constant defection. -/
theorem single_successor_ceiling (A : Routing (Fin 4) (1/10)) (f : Fin 4 → Fin 4)
    (hf : ∀ x j, 0 < A.weight x j → j = f x) :
    ∃ i, thinnedLoss (A.hitColumn i) (loss 555) 0 1 ≤ 22089/200000 := by
  let B : Routing (Fin 4) (1/10) := {
    weight := fun x j ↦ if j=f x then 1/10 else 0
    row_le := fun x ↦ by simp
    nonneg := fun x j ↦ by split <;> norm_num
    positive := by norm_num
    lt_one := by norm_num }
  have hw (x j) : A.weight x j ≤ B.weight x j := by
    by_cases he : j=f x
    · simpa [B,he] using (single_le_sum (fun y _ ↦ A.nonneg x y) (mem_univ j)).trans (A.row_le x)
    · simpa [B,he] using (not_lt.mp fun h ↦ he (hf x j h))
  obtain ⟨rec, i, hcert⟩ := successor_check f
  have hh (x) : B.firstHit x i = (units f x i : ℝ)/1000 := by
    symm
    apply congrFun (B.first_hit_unique i (fun y ↦ (units f y i : ℝ)/1000) ?_) x
    funext y
    by_cases he : y=i
    · simp [Routing.hitStep,he,units]
    · simp only [Routing.hitStep,ite_eq_right he,B,ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,↓reduceIte]
      have he' : 10*(units f y i : ℝ) = units f (f y) i := by exact_mod_cast rec y i he
      linarith
  refine ⟨i,?_⟩
  have hm := count_mean_mono_prob (otherVoters i) (q := fun x ↦ A.firstHit x i)
    (r := fun x ↦ B.firstHit x i) (k := 0) (l := loss 555)
    (fun x _ ↦ (A.first_hit_mem ..).1) (fun x _ ↦ (B.first_hit_mem ..).2)
    (fun x _ ↦ B.first_hit_mono A hw x i) (fun j _ _ ↦ loss_mono (by norm_num) (Nat.le_succ j))
  rw [thinned_loss_one]
  apply hm.trans
  let xs : List (Fin 4) := [i+1,i+2,i+3]
  have hn : xs.Nodup := by fin_cases i <;> decide
  have he : univ.erase i = xs.toFinset := by fin_cases i <;> decide
  have hp : (otherVoters i).Perm xs := by rw [otherVoters,he]; exact List.toFinset_toList hn
  rw [count_mean_perm (hp.map _) _ _, ← thinned_loss_one, List.map_cons, List.map_cons,
    List.map_cons, List.map_nil, triple]
  simp_rw [hh]
  dsimp only at hcert
  have hr : 1000000*((units f (i+1) i : ℝ)+units f (i+2) i+units f (i+3) i) -
      1000*((units f (i+1) i : ℝ)*units f (i+2) i+(units f (i+2) i : ℝ)*units f (i+3) i+
      (units f (i+1) i : ℝ)*units f (i+3) i) +
      555*(units f (i+1) i : ℝ)*units f (i+2) i*units f (i+3) i ≤ 110445000 := by exact_mod_cast hcert
  linarith only [hr]

/-- A sustaining adaptive profile above the best cycle price must split an honest
expected-call row. The explicit split attains such a price, so every optimizer splits. -/
theorem split_forced {G : Network 4} (P : Profile G) {b c : ℝ} (hb : 0 < b)
    (h : AdaptiveBenefit P otherVoters (loss 555) (1/10) b c) (hr : 22089/200000 < c/b) :
    ∃ x j k, j ≠ k ∧ 0 < (directCalls (openProfile P) x j) ∧
      0 < (directCalls (openProfile P) x k) := by
  classical
  let A := expectedRouting (openProfile P) (by norm_num : (0:ℝ)<1/10) (by norm_num) h.1
  by_contra hn
  push Not at hn
  have hrow (x) : ∃ j, ∀ k, 0 < A.weight x k → k=j := by
    by_cases he : ∃ j, 0 < A.weight x j
    · obtain ⟨j,hj⟩ := he
      refine ⟨j,fun k hk ↦ by
        by_contra hne
        exact (not_lt_of_ge (hn x k j hne (ENNReal.toReal_pos_iff.mp hk).1)) (ENNReal.toReal_pos_iff.mp hj).1⟩
    · exact ⟨0,fun k hk ↦ (he ⟨k,hk⟩).elim⟩
  choose f hf using hrow
  obtain ⟨i, hi⟩ := single_successor_ceiling A f hf
  have ht := h.thinning A.positive A.lt_one hb (loss_mono (by norm_num)) i
    (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  change c/b*1 ≤ thinnedLoss (A.hitColumn i) (loss 555) 0 1 at ht
  rw [mul_one] at ht
  exact hr.not_ge (ht.trans hi)

end ProgramEquilibrium.MixedBenefit
