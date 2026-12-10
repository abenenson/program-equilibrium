module

public import ProgramEquilibrium.AdaptiveBehavior
public import ProgramEquilibrium.AdaptiveBenefit
public import ProgramEquilibrium.Supermodular
public import ProgramEquilibrium.PivotalBenefit

/-! # Symmetric public-good prices under real expected direct-call budgets -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
variable {n : ℕ} {G : Network n} {p b c : ℝ}

/-- The copy policy implements its real routing exactly at the given budget. -/
theorem Routing.realize {p : ℝ} (Q : Routing (Fin n) p) (hg : ∀ x j, 0 < Q.weight x j → G x j) :
    let S := Q.copyPolicy G
    WithinBudget S p ∧ Cooperates (install S) ∧ ExpectedBudget (install S) p ∧
      (∀ x j, route S x j = ENNReal.ofReal (Q.weight x j)) ∧
      (copyRouting S Q.positive Q.lt_one (Q.budget_copy_policy hg)).firstHit = Q.firstHit := by
  refine ⟨Q.budget_copy_policy hg,Q.cooperates_copy_policy hg,?_,Q.route_copy_policy hg,?_⟩
  · simpa only [ExpectedBudget,WithinBudget,direct_calls_install] using Q.budget_copy_policy hg
  · rw [Q.copy_routing_copy_policy hg]

/-- For any real budget and monotone count loss, an adaptive equilibrium can be
replaced by a one-call copy policy with exactly the same direct-call matrix.
This also applies to asymmetric voter lists and to the beneficiary as a voter. -/
theorem adaptive_copy_dominates {P : Profile G} {voters : Fin n → List (Fin n)} {l : ℕ → ℝ}
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (hl : Monotone l)
    (h : AdaptiveBenefit P voters l p b c) :
    ∃ R : Routing (Fin n) p,
      R.weight = (expectedRouting (openProfile P) hp hp' h.1).weight ∧
      AdaptiveBenefit (policyProgram (R.copyPolicy G)) voters l p b c := by
  let A := expectedRouting (openProfile P) hp hp' h.1
  exact ⟨A,rfl,(adaptive_benefit_policy_program_iff _).mpr (h.copy_policy hp hp' hb hl)⟩

/-- The compact graph-specific optima for additive and unanimity benefits are attained
by one-call policies at every real budget in the open unit interval. -/
theorem adaptive_graph_optima_real [Nonempty (Fin n)] (G : Network n)
    (hp : 0 < p) (hp' : p < 1) :
    (∃ S : Policies G,
      ExpectedBudget (openProfile (policyProgram S)) p ∧ Cooperates (openProfile (policyProgram S)) ∧
      Nash (openProfile (policyProgram S)) 1 (graphPrice G p)) ∧
    (∃ S : Policies G,
      ExpectedBudget (openProfile (policyProgram S)) p ∧ Cooperates (openProfile (policyProgram S)) ∧
      UnanimityNash (openProfile (policyProgram S)) 1 (Routing.graphValue G p Routing.leastUnanimity)) := by
  constructor
  · obtain ⟨Q,hG,hopt,_⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
    obtain ⟨hs,hc,hbud,_,he⟩ := Q.realize hG
    refine ⟨Q.copyPolicy G,?_⟩
    simp only [open_policy_program]
    refine ⟨hbud,hc,(nash_iff_exposure _ hp hp' hs hc (by norm_num)).mpr ?_⟩
    intro i
    simpa only [div_one,Routing.exposure,he,hopt] using
      (show Routing.leastExposure Q.firstHit ≤ Q.exposure i from inf'_le _ (mem_univ i))
  · obtain ⟨Q,hG,hopt,_⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_unanimity
    obtain ⟨hs,hc,hbud,_,he⟩ := Q.realize hG
    refine ⟨Q.copyPolicy G,?_⟩
    simp only [open_policy_program]
    refine ⟨hbud,hc,hc.terminates,?_⟩
    apply ((sustains_unanimity_iff _ hp hp' hs hc (by norm_num : (0:ℝ)<1)).mpr ?_).2.2
    intro i
    simpa only [div_one,Routing.unanimityPrice,he,hopt] using
      (show Routing.leastUnanimity Q.firstHit ≤ _ from inf'_le _ (mem_univ i))

private theorem repackage {q : ℝ} {S : Policies G} {l : ℕ → ℝ}
    (h : SustainsBenefit S otherVoters l q b c) (hs : ExpectedBudget (install S) p) :
    AdaptiveBenefit (policyProgram S) otherVoters l p b c := by
  unfold AdaptiveBenefit
  rw [open_policy_program]
  exact ⟨hs,h.2⟩

variable {f : ℕ → ℝ}
local notation "ℓ" => benefitLoss (n-1) f

private theorem stopBenefit (q : ℝ) (hb : 0 < b) (hf : Monotone f) (hc : c ≤ 0) :
    SustainsBenefit (fun _ ↦ PMF.pure (.stop true) : Policies G) otherVoters ℓ q b c := by
  refine ⟨stop_budget,stop_cooperates,fun i d ↦ ?_⟩
  exact (mul_nonpos_of_nonpos_of_nonneg hc (missing_prob_mem _ _).1).trans (mul_nonneg hb.le
    (count_mean_bounds (b := f (n-1)-f 0) (mapped_mem _ _) (fun r _ _ ↦
      ⟨sub_nonneg.mpr (hf (Nat.sub_le ..)),sub_le_sub_left (hf (Nat.zero_le _)) _⟩)).1)

/-- The marginal upper bound holds without curvature. A flat last increment yields
exactly the nonpositive costs on every graph. -/
theorem adaptive_flat_price (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hf : Monotone f) (hw : f (n-1) = f (n-2)) :
    (∃ P : Profile G, AdaptiveBenefit P otherVoters ℓ p b c) ↔ c ≤ 0 := by
  constructor
  · rintro ⟨P,h⟩
    let i : Fin n := ⟨0,by omega⟩
    have he := le_marginal_of_thinned_loss (l := ℓ) (by simp [benefitLoss])
      (fun s hs ↦ h.thinning hp hp' hb (benefit_loss_mono _ hf) i (s := s) hs)
    have hw' : increment ℓ 0 = 0 := by simp [increment,benefitLoss,hw,show n-1-1=n-2 by omega]
    simpa [hw'] using (div_le_iff₀ hb).mp (by simpa [hw'] using he : c/b ≤ 0)
  · intro hc
    let S : Policies G := fun _ ↦ PMF.pure (.stop true)
    apply Exists.intro (policyProgram S)
    apply repackage (q := 0)
    · exact stopBenefit 0 hb hf hc
    · intro x
      simpa only [S,direct_calls_install] using
        (show ∑ j, route S x j ≤ ENNReal.ofReal p from (stop_budget (p := 0) x).trans (by simp))

/-- A positive last increment gives some positive adaptive price on a complete graph. -/
theorem adaptive_zero_on_every_graph_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) (hf : Monotone f) :
    (∀ (G : Network n) (c : ℝ), (∃ P : Profile G, AdaptiveBenefit P otherVoters ℓ p b c) ↔
      c ≤ 0) ↔ f (n-1) = f (n-2) := by
  refine ⟨fun h ↦ ?_, fun hw G c ↦ adaptive_flat_price hn hp hp' hb hf hw⟩
  apply (zero_on_every_graph_iff hn hp hp' hb hf).mp
  exact fun G c ↦ (adaptive_benefit_prices_iff hp hp' hb (benefit_loss_mono _ hf)).symm.trans (h G c)

/-- Quorums short of all peers have zero price on every graph, even for adaptive programs. -/
theorem adaptive_quorum_price (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    {k : ℕ} (hk : k ≤ n-2) :
    (∃ P : Profile G, AdaptiveBenefit P otherVoters
      (benefitLoss (n-1) (fun j ↦ if k ≤ j then 1 else 0)) p b c) ↔ c ≤ 0 := by
  apply adaptive_flat_price hn hp hp' hb
  · intro x y h
    dsimp only
    split_ifs <;> norm_num
    omega
  · simp [hk,show k ≤ n-1 by omega]

private theorem budget_independent_price {voters : Fin n → List (Fin n)} {l : ℕ → ℝ}
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (hl : Monotone l) {C : Prop}
    (hprice : ∀ q : ℝ, 0 < q → q < 1 →
      ((∃ S : Policies G, SustainsBenefit S voters l q b c) ↔ C)) :
    (∃ P : Profile G, AdaptiveBenefit P voters l p b c) ↔ C := by
  exact (adaptive_benefit_prices_iff hp hp' hb hl).trans (hprice p hp hp')

/-- Counting the beneficiary gives zero price for every lower quorum and price one
for unanimity, also under a real expected budget. -/
theorem adaptive_inclusive_quorums (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    (∀ k ≤ n-1, (∃ P : Profile G, AdaptiveBenefit P allVoters (quorumCountLoss n k) p b c) ↔
      c ≤ 0) ∧ ((∃ P : Profile G, AdaptiveBenefit P allVoters (quorumCountLoss n n) p b c) ↔
      c ≤ b) := by
  have hm (k) : Monotone (quorumCountLoss n k) := by
    intro x y h
    unfold quorumCountLoss
    split_ifs <;> norm_num
    omega
  exact ⟨fun k hk ↦ budget_independent_price hp hp' hb (hm k)
    (fun _ h₀ h₁ ↦ exists_sustains_own_quorum_iff hn hk h₀ h₁ hb),
    budget_independent_price hp hp' hb (hm n)
      (fun _ _ _ ↦ exists_sustains_own_unanimity_iff (by omega) hb)⟩

private theorem col {P : Profile G} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (hf : Monotone f)
    (h : AdaptiveBenefit P otherVoters ℓ p b c) (i : Fin n) :
    let A := expectedRouting (openProfile P) hp hp' h.1
    c/b ≤ increment ℓ 0 * A.exposure i ∧ c/b ≤ countMean (A.hitColumn i) ℓ 0 := by
  let A := expectedRouting (openProfile P) hp hp' h.1
  have he (s) (hs : s ∈ Set.Icc 0 1) : c/b*s ≤ thinnedLoss (A.hitColumn i) ℓ 0 s :=
    h.thinning hp hp' hb (benefit_loss_mono _ hf) i hs
  exact ⟨by simpa using le_marginal_of_thinned_loss (by simp [benefitLoss]) he,
    by simpa using he 1 ⟨zero_le_one,le_rfl⟩⟩

/-- With decreasing marginal benefits, the price on each graph is its additive price
times the last increment. A copy policy on an optimizing routing attains the endpoint. -/
theorem adaptive_concave_graph_price_iff [Nonempty (Fin n)] (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) (hf : Monotone f) (hconc : AntitoneOn (increment f) (Set.Iio (n-1))) :
    (∃ P : Profile G, AdaptiveBenefit P otherVoters ℓ p b c) ↔
      c/b ≤ increment ℓ 0 * graphPrice G p := by
  let w := increment ℓ 0
  have hw : 0 ≤ w := sub_nonneg.mpr (benefit_loss_mono _ hf (Nat.le_succ 0))
  obtain ⟨Q,hG,hopt,hmax⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  constructor
  · rintro ⟨P,h⟩
    let A := expectedRouting (openProfile P) hp hp' h.1
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty A.exposure
    have he : Routing.leastExposure A.firstHit = A.exposure i := hi
    exact (col hp hp' hb hf h i).1.trans (mul_le_mul_of_nonneg_left
      (he ▸ hmax A (expected_routing_supported P hp hp' h.1)) hw)
  · intro ht
    obtain ⟨hS,hc,hbud,_,hh⟩ := Q.realize hG
    refine ⟨_,repackage (q := p) ?_ hbud⟩
    apply (sustains_benefit_submodular_iff _ hp hp' hS hc hb hf hconc).mpr
    intro i
    rw [Routing.exposure, hh]
    exact ht.trans (mul_le_mul_of_nonneg_left (hopt.trans_le (inf'_le _ (mem_univ i))) hw)

/-- The derivative bound, including the explicit non-Hamiltonian gap and expected
routing rigidity at a positive marginal price. Necessity needs no curvature. -/
theorem adaptive_marginal_ceiling (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hf : Monotone f) {P : Profile G} (h : AdaptiveBenefit P otherVoters ℓ p b c) :
    c/b ≤ increment ℓ 0 * threshold n p ∧
      ((¬ ∃ σ, SpanningCycle G σ) → c/b ≤ increment ℓ 0 * (threshold n p - Routing.uniformGap n p)) ∧
    (0 < increment ℓ 0 → c/b = increment ℓ 0 * threshold n p →
        ∃ σ, SpanningCycle G σ ∧ (expectedRouting (openProfile P) hp hp' h.1).OnCycle σ) := by
  let A := expectedRouting (openProfile P) hp hp' h.1
  let w := increment ℓ 0
  have hw : 0 ≤ w := sub_nonneg.mpr (benefit_loss_mono _ hf (Nat.le_succ 0))
  have hcol := fun i ↦ (col hp hp' hb hf h i).1
  have hm : c/b ≤ w*A.meanExposure := by
    by_cases hz : w = 0
    · simpa [w,hz] using (show c/b ≤ w*A.exposure ⟨0,by omega⟩ from hcol _)
    · have hw' := lt_of_le_of_ne hw (Ne.symm hz)
      rw [mul_comm w]
      apply (div_le_iff₀ hw').mp
      apply A.le_mean_exposure (by simp; omega)
      intro i
      apply (div_le_iff₀ hw').mpr
      simpa [mul_comm,w] using hcol i
  have hg := expected_routing_supported P hp hp' h.1
  refine ⟨hm.trans (mul_le_mul_of_nonneg_left (by simpa using A.mean_exposure_le (by simp; omega)) hw),
    fun hG ↦ hm.trans (mul_le_mul_of_nonneg_left (A.mean_exposure_le_sub_gap hn hG hg) hw),?_⟩
  intro hw' ht
  obtain ⟨σ,hs⟩ := (A.additive_critical_iff (by simpa using hn)).mp (by
    intro i
    have hi := hcol i
    rw [ht] at hi
    simpa using (le_of_mul_le_mul_left hi hw'))
  exact ⟨σ,(spanning_cycle_iff σ).mpr ⟨fun x ↦ hg x _ (by change 0 < A.weight x (σ x); simp [hs.2,hp]),hs.1⟩,hs⟩

/-- The circumference deficit scales by the last marginal benefit in the adaptive
price ceiling. This bound for concave benefits only needs monotonicity. -/
theorem adaptive_marginal_circumference_gap [Nonempty (Fin n)] (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) (hf : Monotone f) {P : Profile G} (h : AdaptiveBenefit P otherVoters ℓ p b c)
    {L : ℕ} (hL : Routing.CycleLengthBound G L) :
    c/b ≤ increment ℓ 0 * (threshold n p - Routing.circumferenceGap n L p) := by
  let A := expectedRouting (openProfile P) hp hp' h.1
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty A.exposure
  have hmin (j) : A.exposure i ≤ A.exposure j := hi ▸ inf'_le _ (mem_univ j)
  have hn : 0 < n := by simpa using (Fintype.card_pos (α := Fin n))
  have hmean := A.mean_exposure_le_circumference_gap hn hL (expected_routing_supported P hp hp' h.1)
  exact (col hp hp' hb hf h i).1.trans (mul_le_mul_of_nonneg_left
    ((A.le_mean_exposure Fintype.card_pos hmin).trans hmean)
    (sub_nonneg.mpr (benefit_loss_mono _ hf (Nat.le_succ 0))))

/-- Convex benefits have the geometric-column ceiling. At a positive last increment
equality forces the expected direct-call matrix onto an allowed spanning cycle. -/
theorem adaptive_supermodular_ceiling (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hf : Monotone f) (hconv : MonotoneOn (increment f) (Set.Iio (n-1))) {P : Profile G}
    (h : AdaptiveBenefit P otherVoters ℓ p b c) :
    c/b ≤ countMean (cycleColumn n p) ℓ 0 ∧
      (0 < increment ℓ 0 → c/b = countMean (cycleColumn n p) ℓ 0 →
        ∃ σ, SpanningCycle G σ ∧ (expectedRouting (openProfile P) hp hp' h.1).OnCycle σ) := by
  let A := expectedRouting (openProfile P) hp hp' h.1
  obtain ⟨i,hi⟩ := A.exists_column_loss_le hn hf hconv
  refine ⟨((col hp hp' hb hf h i).2).trans hi,?_⟩
  intro hw ht
  obtain ⟨σ,hs⟩ : ∃ σ, A.OnCycle σ := by
    by_contra hno
    obtain ⟨j,hj⟩ := A.exists_column_loss_lt hn hno (benefit_loss_mono _ hf)
      (antitone_increment_loss hf hconv) hw
    exact hj.not_ge (ht ▸ (col hp hp' hb hf h j).2)
  have hg := expected_routing_supported P hp hp' h.1
  exact ⟨σ,(spanning_cycle_iff σ).mpr ⟨fun x ↦ hg x _ (by
    change 0 < A.weight x (σ x); simp [hs.2,hp]),hs.1⟩,hs⟩

/-- At the convex price with a positive last increment, actual constant-defection
losses, entry probabilities and cycle hits coincide at every root. -/
theorem adaptive_supermodular_saturation (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hf : Monotone f) (hconv : MonotoneOn (increment f) (Set.Iio (n-1))) {P : Profile G}
    (h : AdaptiveBenefit P otherVoters ℓ p b c) (hw : 0 < increment ℓ 0)
    (ht : c/b = countMean (cycleColumn n p) ℓ 0) :
    AdaptiveSaturation P (expectedRouting (openProfile P) hp hp' h.1) := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h.1
  obtain ⟨σ,_,hσ⟩ := (adaptive_supermodular_ceiling hn hp hp' hb hf hconv h).2 hw ht
  apply saturation_of_loss P hp hp' h.1 h.2.1 σ hσ
  intro x i hxi
  let R := replace M i (defect _ i)
  have hcol : countMean (A.hitColumn i) ℓ 0 = c/b :=
    (count_mean_perm (A.hit_column_on_cycle hσ i) _ _).trans ht.symm
  have test := h.2.2 i (defect _ i)
  change c * missingProb R i ≤ b * countMean ((otherVoters i).map (missingProb R)) ℓ 0 at test
  have own : missingProb R i = 1 := by simp [missingProb,R,mass_defect]
  rw [own,mul_one,mul_comm b] at test
  apply eq_of_voter_mean_ge (S := univ.erase i) (q := missingProb R)
    (r := fun y ↦ A.firstHit y i) hp' (fun y _ ↦ (missing_prob_mem R y).1)
    (fun y hy ↦ ?_) (fun y _ ↦ (defect_loss_le_entry M h.2.1 y i).trans
      (entry_le_first_hit M hp hp' h.1 y i)) (benefit_loss_mono _ hf) hw
    (hcol.le.trans ((div_le_iff₀ hb).mpr test)) (mem_erase.mpr ⟨hxi,mem_univ _⟩)
  rw [A.first_hit_of_ne (ne_of_mem_erase hy)]
  simpa using A.weighted_le y zero_le_one (fun j ↦ (A.first_hit_mem j i).2)

/-- The first-call and reply laws at convex equality follow from saturated actual losses. -/
theorem adaptive_supermodular_behavior (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hf : Monotone f) (hconv : MonotoneOn (increment f) (Set.Iio (n-1))) {P : Profile G}
    (h : AdaptiveBenefit P otherVoters ℓ p b c) (hw : 0 < increment ℓ 0)
    (ht : c/b = countMean (cycleColumn n p) ℓ 0) :
    ∃ σ, SpanningCycle G σ ∧ ∀ x,
      singleCall (openProfile P) x (σ x) = ENNReal.ofReal p ∧
      firstCall (openProfile P) x (fun _ _ ↦ 1) = ENNReal.ofReal p ∧
      laterCalls (openProfile P) x (fun _ ↦ 1) = 0 ∧ lossAfterC (openProfile P) x = 0 ∧
      (mass (replace (openProfile P) (σ x) (defect _ _)) x true).toReal = 1-p :=
  adaptive_behavior_of_saturation P hn hp hp' h.1 h.2.1
    (adaptive_supermodular_saturation hn hp hp' hb hf hconv h hw ht)

/-- The convex gap on a graph without a spanning cycle is uniform over adaptive programs. -/
theorem adaptive_supermodular_gap (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hf : Monotone f) (hconv : MonotoneOn (increment f) (Set.Iio (n-1)))
    (hw : 0 < increment ℓ 0) (hG : ¬ ∃ σ, SpanningCycle G σ) :
    ∃ t < countMean (cycleColumn n p) ℓ 0, ∀ b c : ℝ, 0 < b → ∀ P : Profile G,
      AdaptiveBenefit P otherVoters ℓ p b c → c/b ≤ t := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let score (H : Fin n → Fin n → ℝ) := univ.inf' univ_nonempty fun i ↦
    countMean ((otherVoters i).map (fun x ↦ H x i)) ℓ 0
  have hcont : Continuous score := Continuous.finset_inf'_apply univ_nonempty
    fun i _ ↦ continuous_column_loss _ _ _ i
  obtain ⟨R,hE,hmax⟩ := Routing.exists_max_hit_score G hp hp' score hcont
  have hcy : ¬ ∃ σ, R.OnCycle σ := by
    rintro ⟨σ,hσ⟩
    exact hG ⟨σ,(spanning_cycle_iff σ).mpr ⟨fun x ↦ hE x _ (by simp [hσ.2,hp]),hσ.1⟩⟩
  obtain ⟨i,hi⟩ := R.exists_column_loss_lt hn hcy (benefit_loss_mono _ hf)
    (antitone_increment_loss hf hconv) hw
  refine ⟨score R.firstHit,(inf'_le _ (mem_univ i)).trans_lt hi,fun b c hb P h ↦ ?_⟩
  exact (le_inf' _ _ fun j _ ↦ (col hp hp' hb hf h j).2).trans
    (hmax _ (expected_routing_supported P hp hp' h.1))

/-- The same one-call copy cycle implements both sharp curvature prices for a real
budget. Its weights are exactly p on the successor and zero elsewhere. -/
theorem adaptive_curvature_cycle (hp : 0 < p) (hp' : p < 1)
    {σ : Equiv.Perm (Fin n)} (hσ : SpanningCycle G σ) :
    ∃ R : Routing (Fin n) p,
      (∀ x j, R.weight x j = if j = σ x then p else 0) ∧
      ∀ (f : ℕ → ℝ) (b c : ℝ), Monotone f → 0 < b →
      (AntitoneOn (increment f) (Set.Iio (n-1)) →
        c/b ≤ increment (benefitLoss (n-1) f) 0 * threshold n p →
        AdaptiveBenefit (policyProgram (R.copyPolicy G)) otherVoters (benefitLoss (n-1) f) p b c) ∧
      (MonotoneOn (increment f) (Set.Iio (n-1)) →
        c/b ≤ countMean (cycleColumn n p) (benefitLoss (n-1) f) 0 →
        AdaptiveBenefit (policyProgram (R.copyPolicy G)) otherVoters (benefitLoss (n-1) f) p b c) := by
  let A : Routing (Fin n) p := {
    weight := fun x j ↦ if j = σ x then p else 0
    nonneg := fun _ _ ↦ by split <;> positivity
    row_le := fun _ ↦ by simp
    positive := hp, lt_one := hp' }
  have hs : A.OnCycle σ := ⟨((spanning_cycle_iff σ).mp hσ).2,fun _ _ ↦ rfl⟩
  obtain ⟨hS,hc,hbud,_,hh⟩ := A.realize (G := G) (fun x j hj ↦ by
    by_cases h : j = σ x
    · exact h ▸ hσ.1 x
    · simp [A,h] at hj)
  let S := A.copyPolicy G
  let Q := copyRouting S hp hp' hS
  change Q.firstHit = A.firstHit at hh
  refine ⟨A,fun _ _ ↦ rfl,?_⟩
  intro f b c hf hb
  constructor
  · intro hconc ht
    refine repackage (q := p) ?_ hbud
    apply (sustains_benefit_submodular_iff S hp hp' hS hc hb hf hconc).mpr
    intro i
    have hex : Q.exposure i = threshold n p := by
      simpa only [Routing.exposure,hh,Fintype.card_fin] using A.exposure_of_on_cycle hs i
    exact ht.trans_eq (congrArg (_ * ·) hex.symm)
  · intro hconv ht
    refine repackage (q := p) ?_ hbud
    apply (sustains_benefit_supermodular_iff S hp hp' hS hc hb hf hconv).mpr
    intro i
    have hcol : Q.hitColumn i = A.hitColumn i := by simp only [Routing.hitColumn,hh]
    rw [show (copyRouting S hp hp' hS).hitColumn i = _ from hcol]
    exact ht.trans_eq (count_mean_perm (A.hit_column_on_cycle hs i) _ _).symm

end ProgramEquilibrium
