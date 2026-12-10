module

public import ProgramEquilibrium.CutBound
public import ProgramEquilibrium.EntryDomination
public import ProgramEquilibrium.UnanimityThreshold

/-! # Incentive bounds for fully cooperating adaptive honest programs -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p b c : ℝ}

/-- Missing contribution after constant defection at i, evaluated separately at each root. -/
noncomputable def defectLoss (P : Profile G) (x i : Fin n) :=
  1 - (mass (replace P i (defect G i)) x true).toReal

theorem defect_loss_le_entry (P : Profile G) (hc : Cooperates P) (x i : Fin n) :
    defectLoss P x i ≤ (rootEntry P x i).toReal := by
  have he := result_mass_le_replace_add_entry P i (defect G i) (enter x []) true
  rw [result_mass_enter, hc x, result_mass_enter] at he
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (entry_prob_le_one P i (enter x []))
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨mass_ne_top _ _ _, hfin⟩) he
  rw [ENNReal.toReal_add (mass_ne_top _ _ _) hfin, ENNReal.toReal_one] at h
  exact sub_le_iff_le_add'.mpr h

theorem gain_defect_eq_loss (P : Profile G) (hc : Cooperates P) (i : Fin n) :
    gain P b c i (defect G i) = c - b * ∑ x ∈ univ.erase i, defectLoss P x i := by
  simp only [gain, payoff, defectLoss, hc _, mass_defect, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero, sub_zero, mul_one, sum_sub_distrib]
  ring

/-- Constant defection saves c, and each other root can lose its contribution only
if that execution first enters i. -/
theorem gain_defect_ge_entry (P : Profile G) (hc : Cooperates P) (hb : 0 ≤ b) (i : Fin n) :
    c - b * ∑ x ∈ univ.erase i, (rootEntry P x i).toReal ≤ gain P b c i (defect G i) := by
  rw [gain_defect_eq_loss P hc]
  gcongr with x
  exact defect_loss_le_entry P hc x i

/-- Independent roots and the constant-defection test for an arbitrary installed profile. -/
def UnanimityNash (P : Profile G) (b c : ℝ) : Prop :=
  Terminates P ∧ ∀ i (d : Program G i),
    unanimityPayoff (replace P i d) b c i ≤ unanimityPayoff P b c i

theorem cost_le_defect_loss (P : Profile G) (hc : Cooperates P) (hn : Nash P b c) (hb : 0 < b)
    (i : Fin n) : c / b ≤ ∑ x ∈ univ.erase i, defectLoss P x i := by
  have h := sub_nonpos.mpr (hn.2 i (defect _ i))
  change gain P b c i _ ≤ 0 at h
  rw [gain_defect_eq_loss P hc] at h
  exact (div_le_iff₀ hb).mpr (by linarith)

theorem unanimity_cost_le_defect_loss (P : Profile G) (hc : Cooperates P)
    (hn : UnanimityNash P b c) (hb : 0 < b) (i : Fin n) :
    c / b ≤ 1 - ∏ x ∈ univ.erase i, (1 - defectLoss P x i) := by
  have h := hn.2 i (defect _ i)
  simp only [unanimity_payoff_eq, mass_defect, hc _, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero, sub_zero, prod_const_one, mul_one] at h
  simp only [defectLoss, sub_sub_cancel]
  apply (div_le_iff₀ hb).mpr
  linarith

theorem adaptive_cost_le_exposure (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (hc : Cooperates P) (hn : Nash P b c) (hb : 0 < b) (i : Fin n) :
    c / b ≤ (expectedRouting P hp hp' h).exposure i :=
  (cost_le_defect_loss P hc hn hb i).trans (sum_le_sum fun x _ ↦
    (defect_loss_le_entry P hc x i).trans (entry_le_first_hit P hp hp' h x i))

theorem adaptive_cost_le_unanimity_price (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (hc : Cooperates P) (hn : UnanimityNash P b c) (hb : 0 < b)
    (i : Fin n) : c / b ≤ (expectedRouting P hp hp' h).unanimityPrice i := by
  apply (unanimity_cost_le_defect_loss P hc hn hb i).trans
  apply sub_le_sub_left
  exact prod_le_prod₀ (fun x _ ↦ sub_nonneg.mpr ((expectedRouting P hp hp' h).first_hit_mem x i).2)
    fun x _ ↦ sub_le_sub_left ((defect_loss_le_entry P hc x i).trans
      (entry_le_first_hit P hp hp' h x i)) _

theorem expected_routing_supported (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (x j : Fin n)
    (hw : 0 < (expectedRouting (openProfile P) hp hp' h).weight x j) : G x j := by
  by_contra hn
  simp [expectedRouting, direct_calls_open_profile_zero P hn] at hw

namespace Routing
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Minimum additive first-hit exposure over all targets. -/
noncomputable def leastExposure (H : V → V → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i ↦ ∑ x ∈ univ.erase i, H x i

/-- Minimum unanimity loss under copy routing. -/
noncomputable def leastUnanimity (H : V → V → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i ↦ 1 - ∏ x ∈ univ.erase i, (1 - H x i)

/-- Optimal value of a first-hit score over all routings supported on the network. -/
noncomputable def graphValue (G : V → V → Prop) (p : ℝ) (score : (V → V → ℝ) → ℝ) :=
  sSup {v | ∃ Q : Routing V p, (∀ x j, 0 < Q.weight x j → G x j) ∧ v = score Q.firstHit}

omit [Nonempty V] in
theorem graph_value_attained (G : V → V → Prop) (hp : 0 < p) (hp' : p < 1)
    (score : (V → V → ℝ) → ℝ) (hs : Continuous score) :
    ∃ Q : Routing V p, (∀ x j, 0 < Q.weight x j → G x j) ∧
      graphValue G p score = score Q.firstHit ∧ ∀ R : Routing V p,
        (∀ x j, 0 < R.weight x j → G x j) → score R.firstHit ≤ graphValue G p score := by
  obtain ⟨Q, hQ, hm⟩ := exists_max_hit_score G hp hp' score hs
  have he : graphValue G p score = score Q.firstHit := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨Q, hQ, rfl⟩, fun v ⟨R, hR, hv⟩ ↦ hv ▸ hm R hR⟩
  exact ⟨Q, hQ, he, he ▸ hm⟩

theorem continuous_least_exposure : Continuous (leastExposure (V := V)) := by
  unfold leastExposure
  fun_prop

theorem continuous_least_unanimity : Continuous (leastUnanimity (V := V)) := by
  unfold leastUnanimity
  fun_prop

end Routing

/-- The largest minimum additive exposure attainable on the allowed call graph. -/
noncomputable abbrev graphPrice {n : ℕ} [Nonempty (Fin n)] (G : Network n) (p : ℝ) :=
  Routing.graphValue G p Routing.leastExposure

/-- Expected-budget price bound for graph-restricted adaptive programs and unrestricted deviations. -/
theorem adaptive_price_bound [Nonempty (Fin n)] (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hn : Nash (openProfile P) b c) (hb : 0 < b) :
    c / b ≤ Routing.leastExposure (expectedRouting (openProfile P) hp hp' h).firstHit ∧
      Routing.leastExposure (expectedRouting (openProfile P) hp hp' h).firstHit ≤ graphPrice G p := by
  obtain ⟨_, _, _, hm⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  exact ⟨le_inf' _ _ fun i _ ↦ adaptive_cost_le_exposure _ hp hp' h hc hn hb i,
    hm _ (expected_routing_supported P hp hp' h)⟩

/-- The analogous bound for a unanimity benefit uses independent root outcomes. -/
theorem adaptive_unanimity_bound [Nonempty (Fin n)] (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hn : UnanimityNash (openProfile P) b c) (hb : 0 < b) :
    c / b ≤ Routing.leastUnanimity (expectedRouting (openProfile P) hp hp' h).firstHit ∧
      Routing.leastUnanimity (expectedRouting (openProfile P) hp hp' h).firstHit ≤
        Routing.graphValue G p Routing.leastUnanimity := by
  obtain ⟨_, _, _, hm⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_unanimity
  exact ⟨le_inf' _ _ fun i _ ↦ adaptive_cost_le_unanimity_price _ hp hp' h hc hn hb i,
    hm _ (expected_routing_supported P hp hp' h)⟩

/-- Uniform and strict graph-specific ceilings for both games. The optimized costs
are computed on the same feasible set of expected direct-call matrices. -/
theorem adaptive_graph_bounds [Nonempty (Fin n)] (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) :
    graphPrice G p ≤ threshold n p ∧
      Routing.graphValue G p Routing.leastUnanimity ≤ unanimityThreshold n p ∧
      ((¬ ∃ σ, SpanningCycle G σ) → graphPrice G p < threshold n p ∧
        Routing.graphValue G p Routing.leastUnanimity < unanimityThreshold n p) := by
  obtain ⟨A, hA, ha, _⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  obtain ⟨B, hB, hu, _⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_unanimity
  rw [graphPrice, ha, hu]
  have hT := A.le_mean_exposure Fintype.card_pos (c := Routing.leastExposure A.firstHit)
    fun i ↦ inf'_le _ (mem_univ i)
  have ha' := hT.trans (A.mean_exposure_le Fintype.card_pos)
  obtain ⟨i, hi⟩ := B.exists_unanimity_price_le
  have hu' := (inf'_le (fun i ↦ B.unanimityPrice i) (mem_univ i)).trans hi
  simp only [Fintype.card_fin] at ha' hu'
  refine ⟨ha', hu', fun hG ↦ ⟨lt_of_le_of_ne ha' ?_, lt_of_le_of_ne hu' ?_⟩⟩
  · intro he
    obtain ⟨σ, hs⟩ := (A.additive_critical_iff (by simpa using hn)).mp fun i ↦ by
      rw [Fintype.card_fin, ← he]
      exact inf'_le _ (mem_univ i)
    exact hG ⟨σ, (spanning_cycle_iff σ).mpr ⟨fun x ↦ hA x _ (by simpa [hs.2] using hp), hs.1⟩⟩
  · intro he
    obtain ⟨σ, hs⟩ := (B.critical_unanimity_iff (by simpa using hn)).mp fun i ↦ by
      rw [Fintype.card_fin, ← he]
      exact inf'_le _ (mem_univ i)
    exact hG ⟨σ, (spanning_cycle_iff σ).mpr ⟨fun x ↦ hB x _ (by simpa [hs.2] using hp), hs.1⟩⟩

/-- The explicit gap applies directly to the expected call matrix of an adaptive equilibrium. -/
theorem adaptive_cost_le_sub_gap (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : Nash (openProfile P) b c) (hb : 0 < b) (hG : ¬ ∃ σ, SpanningCycle G σ) :
    c/b ≤ threshold n p - Routing.uniformGap n p := by
  let A := expectedRouting (openProfile P) hp hp' h
  exact (A.le_mean_exposure (by simp; omega) (adaptive_cost_le_exposure _ hp hp' h hc hN hb)).trans
    (A.mean_exposure_le_sub_gap hn hG (expected_routing_supported P hp hp' h))

/-- The same explicit mean deficit gives a unanimity ceiling under an adaptive budget. -/
theorem adaptive_unanimity_explicit_gap (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : UnanimityNash (openProfile P) b c) (hb : 0 < b) (hG : ¬ ∃ σ, SpanningCycle G σ) :
    c/b ≤ 1 - (1-unanimityThreshold n p) * Real.exp (Routing.uniformGap n p) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let A := expectedRouting (openProfile P) hp hp' h
  obtain ⟨i,hi⟩ := A.exists_unanimity_price_le_of_deficit (by
    simpa using A.mean_exposure_le_sub_gap hn hG (expected_routing_supported P hp hp' h))
  exact (adaptive_cost_le_unanimity_price _ hp hp' h hc hN hb i).trans (by simpa using hi)

/-- The graph-specific additive optimum obeys the same circumference bound. -/
theorem graph_price_le_circumference_gap [Nonempty (Fin n)] (G : Network n)
    (hp : 0 < p) (hp' : p < 1) {L : ℕ} (hL : Routing.CycleLengthBound G L) :
    graphPrice G p ≤ threshold n p - Routing.circumferenceGap n L p := by
  obtain ⟨A,hG,he,_⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  rw [graphPrice,he]
  have hn : 0 < n := by simpa using (Fintype.card_pos (α := Fin n))
  exact (A.le_mean_exposure (by simpa using hn) fun i ↦ inf'_le _ (mem_univ i)).trans
    (A.mean_exposure_le_circumference_gap hn hL hG)

/-- Both adaptive games inherit the circumference deficit of the expected routing. -/
theorem adaptive_circumference_prices (P : Profile G) (hn : 0 < n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hb : 0 < b) {L : ℕ} (hL : Routing.CycleLengthBound G L) :
    (Nash (openProfile P) b c → c/b ≤ threshold n p - Routing.circumferenceGap n L p) ∧
    (UnanimityNash (openProfile P) b c →
      c/b ≤ 1 - (1 - unanimityThreshold n p) * Real.exp (Routing.circumferenceGap n L p)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A := expectedRouting (openProfile P) hp hp' h
  have hd := A.mean_exposure_le_circumference_gap hn hL (expected_routing_supported P hp hp' h)
  refine ⟨fun hN ↦ (A.le_mean_exposure (by simpa using hn)
    (adaptive_cost_le_exposure _ hp hp' h hc hN hb)).trans hd,fun hN ↦ ?_⟩
  obtain ⟨i,hi⟩ := A.exists_unanimity_price_le_of_deficit (by simpa using hd)
  exact (adaptive_cost_le_unanimity_price _ hp hp' h hc hN hb i).trans (by simpa using hi)

/-- A proper source set bounds adaptive prices by its own geometric threshold. -/
theorem adaptive_cost_le_of_cut (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : Nash (openProfile P) b c) (hb : 0 < b) (s : Finset (Fin n)) (hs : s.Nonempty)
    (hcut : ∀ x ∉ s, ∀ y ∈ s, ¬G x y) : c/b ≤ threshold s.card p :=
  (expectedRouting (openProfile P) hp hp' h).price_le_of_cut s hs
    (fun x hx y hy ↦ by simp [expectedRouting, direct_calls_open_profile_zero P (hcut x hx y hy)])
    (adaptive_cost_le_exposure _ hp hp' h hc hN hb)

end ProgramEquilibrium
