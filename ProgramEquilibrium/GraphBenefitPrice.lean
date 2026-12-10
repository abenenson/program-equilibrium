module

public import ProgramEquilibrium.AdaptiveCurvature

/-! # The exact graph price for every monotone count benefit

The normalized loss polynomial extends to the marginal incentive at zero.
Minimizing this continuous extension over the closed interval includes rare
defection as well as an interior or constant-defection test.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset Set
variable {n : ℕ} {G : Network n} {p b c : ℝ}

/-- The polynomial extending the difference quotient of the thinned expected loss. -/
noncomputable def lossSlope (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  match h with
  | [] => 0
  | x :: xs => lossSlope xs l k s + x * (thinnedLoss xs l (k+1) s - thinnedLoss xs l k s)

theorem mul_loss_slope (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    s * lossSlope h l k s = thinnedLoss h l k s - l k := by
  induction h with
  | nil => simp [lossSlope,thinnedLoss,countMean]
  | cons x xs ih =>
    simp only [lossSlope,mul_add,ih,thinnedLoss,List.map_cons,countMean]
    ring

@[simp] theorem loss_slope_zero (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) :
    lossSlope h l k 0 = increment l k * h.sum := by
  induction h with
  | nil => simp [lossSlope]
  | cons x xs ih => simp [lossSlope,ih,increment]; ring

private theorem continuous_losses {X : Type*} [TopologicalSpace X] {V : Type*}
    (xs : List V) (l : ℕ → ℝ) (k : ℕ) (h : X → V → ℝ) (s : X → ℝ)
    (hh : ∀ v, Continuous (h · v)) (hs : Continuous s) :
    Continuous (fun z ↦ thinnedLoss (xs.map (h z)) l k (s z)) ∧
    Continuous (fun z ↦ lossSlope (xs.map (h z)) l k (s z)) := by
  induction xs generalizing k with
  | nil => exact ⟨continuous_const,continuous_const⟩
  | cons x xs ih =>
    obtain ⟨ht,hd⟩ := ih k
    have ht' := (ih (k+1)).1
    exact ⟨((continuous_const.sub (hs.mul (hh x))).mul ht).add ((hs.mul (hh x)).mul ht'),
      hd.add ((hh x).mul (ht'.sub ht))⟩

/-- Minimum incentive ratio for one column, including the limit at zero. -/
noncomputable def leastRate (h : List ℝ) (l : ℕ → ℝ) :=
  sInf (lossSlope h l 0 '' Icc 0 1)

private theorem slope_continuous (h : List ℝ) (l : ℕ → ℝ) :
    Continuous (lossSlope h l 0) := by
  simpa using (continuous_losses h l 0 (fun _ : ℝ ↦ id)
    id (fun _ ↦ continuous_const) continuous_id).2

theorem le_least_rate_iff (h : List ℝ) (l : ℕ → ℝ) (hz : l 0 = 0) (v : ℝ) :
    v ≤ leastRate h l ↔ ∀ s ∈ Icc (0:ℝ) 1, v*s ≤ thinnedLoss h l 0 s := by
  have hcont := slope_continuous h l
  have hne := (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)).image (lossSlope h l 0)
  constructor
  · intro hv s hs
    have he := hv.trans (csInf_le (isCompact_Icc.bddBelow_image hcont.continuousOn)
      (mem_image_of_mem _ hs))
    simpa only [mul_comm v s,mul_loss_slope,hz,sub_zero] using
      (mul_le_mul_of_nonneg_left he hs.1)
  · intro ht
    apply le_csInf hne
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with he|he
    · subst s
      simpa using le_marginal_of_thinned_loss hz ht
    · apply le_of_mul_le_mul_left _ he
      simpa only [mul_comm s v,mul_loss_slope,hz,sub_zero] using ht s hs

/-- Worst target and worst defection rate for a first-hit matrix. -/
noncomputable def benefitScore [Nonempty (Fin n)] (l : ℕ → ℝ)
    (H : Fin n → Fin n → ℝ) := univ.inf' univ_nonempty fun i ↦
  leastRate ((otherVoters i).map (fun x ↦ H x i)) l

private theorem continuous_benefitScore [Nonempty (Fin n)] (l : ℕ → ℝ) :
    Continuous (benefitScore (n := n) l) := by
  apply Continuous.finset_inf'_apply univ_nonempty
  intro i _
  apply isCompact_Icc.continuous_sInf
  exact (continuous_losses (otherVoters i) l 0 (fun (z : (Fin n → Fin n → ℝ) × ℝ) x ↦ z.1 x i) Prod.snd
    (fun _ ↦ by fun_prop) continuous_snd).2

/-- The best sustainable ratio is the maximum over routings of the minimum normalized
column loss over targets and defection rates, without any curvature restriction.
The same maximizing copy policy works for all costs below the graph price. -/
theorem adaptive_monotone_graph_price [Nonempty (Fin n)] (G : Network n)
    (hp : 0 < p) (hp' : p < 1) (l : ℕ → ℝ) (hl : Monotone l) (hz : l 0 = 0) :
    ∃ Q : Routing (Fin n) p, (∀ x j, 0 < Q.weight x j → G x j) ∧
      Routing.graphValue G p (benefitScore l) = benefitScore l Q.firstHit ∧
      ∀ (b c : ℝ), 0 < b →
        ((∃ P : Profile G, AdaptiveBenefit P otherVoters l p b c) ↔
          c/b ≤ Routing.graphValue G p (benefitScore l)) ∧
        (c/b ≤ Routing.graphValue G p (benefitScore l) →
          SustainsBenefit (Q.copyPolicy G) otherVoters l p b c) := by
  obtain ⟨Q,hG,he,hmax⟩ := Routing.graph_value_attained G hp hp' _ (continuous_benefitScore l)
  refine ⟨Q,hG,he,fun b c hb ↦ ?_⟩
  have att (ht : c/b ≤ Routing.graphValue G p (benefitScore l)) :
      SustainsBenefit (Q.copyPolicy G) otherVoters l p b c := by
    apply (sustains_benefit_iff_thinning _ hp hp' (Q.budget_copy_policy hG)
      (Q.cooperates_copy_policy hG) hb hl).mpr
    rw [Q.copy_routing_copy_policy hG]
    intro i
    apply (le_least_rate_iff _ _ hz _).mp
    exact (ht.trans_eq he).trans (inf'_le _ (mem_univ i))
  refine ⟨⟨fun ⟨P,h⟩ ↦ ?_,fun ht ↦ ⟨_,(adaptive_benefit_policy_program_iff _).mpr (att ht)⟩⟩,att⟩
  apply le_trans _ (hmax _ (expected_routing_supported P hp hp' h.1))
  apply le_inf' _ _ fun i _ ↦ (le_least_rate_iff _ _ hz _).mpr ?_
  exact fun s hs ↦ h.thinning hp hp' hb hl i hs

/-- The smallest peer-benefit loss across columns under immediate constant defection. -/
noncomputable def leastConstantLoss [Nonempty (Fin n)] (f : ℕ → ℝ) (H : Fin n → Fin n → ℝ) :=
  univ.inf' univ_nonempty fun i ↦
    countMean ((otherVoters i).map (fun x ↦ H x i)) (benefitLoss (n-1) f) 0

/-- For convex benefits constant defection binds at every routing, so the exact
graph price optimizes just the endpoint losses, including on non-Hamiltonian graphs. -/
theorem adaptive_convex_graph_price_iff [Nonempty (Fin n)] (G : Network n)
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (f : ℕ → ℝ) (hf : Monotone f)
    (hconv : MonotoneOn (increment f) (Set.Iio (n-1))) :
    (∃ P : Profile G, AdaptiveBenefit P otherVoters (benefitLoss (n-1) f) p b c) ↔
      c/b ≤ Routing.graphValue G p (leastConstantLoss f) := by
  let l := benefitLoss (n-1) f
  let score := fun H : Fin n → Fin n → ℝ ↦ univ.inf' univ_nonempty fun i ↦
    countMean ((otherVoters i).map (fun x ↦ H x i)) l 0
  have hs : Continuous score := Continuous.finset_inf'_apply univ_nonempty
    fun i _ ↦ continuous_column_loss _ _ _ i
  obtain ⟨Q,hG,he,hmax⟩ := Routing.graph_value_attained G hp hp' score hs
  constructor
  · rintro ⟨P,hP⟩
    apply le_trans _ (hmax _ (expected_routing_supported P hp hp' hP.1))
    apply le_inf' _ _ fun i _ ↦ ?_
    simpa only [mul_one,thinned_loss_one] using
      hP.thinning hp hp' hb (benefit_loss_mono _ hf) i (s := 1) ⟨zero_le_one,le_rfl⟩
  · intro ht
    refine ⟨policyProgram (Q.copyPolicy G),(adaptive_benefit_policy_program_iff (Q.copyPolicy G)).mpr ?_⟩
    apply (sustains_benefit_supermodular_iff _ hp hp' (Q.budget_copy_policy hG)
      (Q.cooperates_copy_policy hG) hb hf hconv).mpr
    rw [Q.copy_routing_copy_policy hG]
    exact fun i ↦ (ht.trans_eq he).trans (inf'_le _ (mem_univ i))

end ProgramEquilibrium
