module

public import ProgramEquilibrium.PolicyRigidity
public import ProgramEquilibrium.CutBound

/-! # Sharp cost threshold, copy-cycle rigidity and the strict non-Hamiltonian gap -/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ}

/-- The required incentive at every root bounds the price by mean copy exposure. -/
theorem Sustains.cost_le_mean_exposure {S : Policies G} {b c : ℝ} (h : Sustains S p b c)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    c / b ≤ (copyRouting S hp hp' h.1).meanExposure :=
  Routing.le_mean_exposure _ (by simpa only [Fintype.card_fin] using hn)
    ((nash_iff_exposure S hp hp' h.1 h.2.1 hb).mp h.2.2)

private theorem spans_of_onCycle (Q : Routing (Fin n) (p : ℝ))
    (hE : ∀ x j, 0 < Q.weight x j → G x j) {σ : Equiv.Perm (Fin n)} (hσ : Q.OnCycle σ) :
    SpanningCycle G σ := by
  refine (spanning_cycle_iff σ).mpr ⟨fun x ↦ hE x _ ?_, hσ.1⟩
  simpa only [hσ.2, ↓reduceIte] using Q.positive

/-- The price bound for any sustaining one-call profile. -/
theorem Sustains.cost_le_threshold {S : Policies G} {b c : ℝ} (h : Sustains S p b c)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) : c / b ≤ threshold n p := by
  apply (h.cost_le_mean_exposure hn hp hp' hb).trans
  simpa only [Fintype.card_fin, threshold] using
    (copyRouting S hp hp' h.1).mean_exposure_le (by simpa only [Fintype.card_fin] using hn)

/-- At the threshold, the entire policy is a copy-cycle law on an allowed spanning cycle. -/
theorem sustains_at_threshold_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) {b c : ℝ}
    (hb : 0 < b) (hc : c / b = threshold n p) (S : Policies G) :
    Sustains S p b c ↔ ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle p hp'.le σ hσ.1 := by
  constructor
  · intro h
    let R := copyRouting S hp hp' h.1
    have hn' : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    have he := h.cost_le_mean_exposure (by omega) hp hp' hb
    rw [hc] at he
    obtain ⟨σ, hσ⟩ := R.exists_on_cycle_of_mean_eq hn' ((R.mean_exposure_le (by omega)).antisymm
      (by simpa only [Fintype.card_fin, threshold] using he))
    have hspan := spans_of_onCycle R (fun _ _ ↦ allowed_of_copy_weight_pos S) hσ
    refine ⟨σ, hspan, eq_copy_cycle_of_full_weight S hp hp' h.1 h.2.1 σ hspan.1 fun x ↦ ?_⟩
    change R.weight x (σ x) = _
    simpa only [↓reduceIte] using hσ.2 x (σ x)
  · rintro ⟨σ, hσ, rfl⟩
    exact sustains_copy_cycle hp hp' σ hσ hb hc.le

/-- The one-call equilibrium price obeys the deficit for any bound on cycle lengths. -/
theorem Sustains.cost_le_circumference_gap {S : Policies G} {b c : ℝ} (h : Sustains S p b c)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) {L : ℕ}
    (hL : Routing.CycleLengthBound G L) :
    c/b ≤ threshold n p - Routing.circumferenceGap n L p :=
  (h.cost_le_mean_exposure hn hp hp' hb).trans
    ((copyRouting S hp hp' h.1).mean_exposure_le_circumference_gap hn hL
      fun _ _ ↦ allowed_of_copy_weight_pos S)

/-- Explicit additive price ceiling for a graph without a spanning cycle. -/
theorem Sustains.cost_le_sub_gap {S : Policies G} {b c : ℝ} (h : Sustains S p b c)
    (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (hG : ¬ ∃ σ, SpanningCycle G σ) :
    c / b ≤ threshold n p - Routing.uniformGap n p :=
  (h.cost_le_mean_exposure (by omega) hp hp' hb).trans
    ((copyRouting S hp hp' h.1).mean_exposure_le_sub_gap hn hG fun _ _ ↦ allowed_of_copy_weight_pos S)

/-- The last geometric term is lost on any graph that is not strongly connected. -/
theorem Sustains.cost_le_of_not_strongly_connected {S : Policies G} {b c : ℝ} (h : Sustains S p b c)
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (hG : ¬ ∀ x y, Relation.ReflTransGen G x y) :
    c / b ≤ threshold n p - (p : ℝ)^(n-1) :=
  (copyRouting S hp hp' h.1).price_le_of_not_strongly_connected (fun _ _ ↦ allowed_of_copy_weight_pos S)
    hG ((nash_iff_exposure S hp hp' h.1 h.2.1 hb).mp h.2.2)

/-- The explicit price ceiling witnesses the uniform strict gap. -/
theorem strict_gap (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hG : ¬ ∃ σ, SpanningCycle G σ) : ∃ t : ℝ, t < threshold n p ∧
      ∀ (b c : ℝ), 0 < b → ∀ S : Policies G, Sustains S p b c → c / b ≤ t :=
  ⟨_, sub_lt_self _ (Routing.uniform_gap_pos (by omega : 0 < n) (by exact_mod_cast hp)
    (by exact_mod_cast hp')), fun _ _ hb _ h ↦ h.cost_le_sub_gap hn hp hp' hb hG⟩

/-- The extremal theorem for public-good program equilibrium on finite call networks. -/
theorem extremal : ExtremalStatement := by
  intro n hn G p hp hp'
  exact ⟨fun _ _ hb _ h ↦ h.cost_le_threshold (by omega) hp hp' hb,
    fun _ _ hb hc S ↦ sustains_at_threshold_iff hn hp hp' hb hc S, strict_gap hn hp hp'⟩

/-- All three claims for the operational semantics and the sharp cooperation threshold. -/
theorem call_network_theorem : CallNetworkStatement := ⟨admissibility, marginal_reduction, extremal⟩

end ProgramEquilibrium
