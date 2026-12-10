module

public import ProgramEquilibrium.AdaptivePrice

/-! # Necessary equality conditions under an expected direct-call budget -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p b c : ℝ}

/-- The expected routing is a spanning cycle, and the defection test realizes
the entire first-entry probability at each root. -/
def AdaptiveSaturation (P : Profile G) (A : Routing (Fin n) p) : Prop :=
  (∃ σ, SpanningCycle G σ ∧ A.OnCycle σ) ∧ ∀ x i,
    defectLoss (openProfile P) x i = (rootEntry (openProfile P) x i).toReal ∧
    (rootEntry (openProfile P) x i).toReal = A.firstHit x i

/-- Equality of all off-diagonal losses with the cycle hits also identifies entry masses. -/
theorem saturation_of_loss (P : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (σ : Equiv.Perm (Fin n)) (hσ : (expectedRouting (openProfile P) hp hp' h).OnCycle σ)
    (he : ∀ x i, x ≠ i → defectLoss (openProfile P) x i =
      (expectedRouting (openProfile P) hp hp' h).firstHit x i) :
    AdaptiveSaturation P (expectedRouting (openProfile P) hp hp' h) := by
  let A := expectedRouting (openProfile P) hp hp' h
  refine ⟨⟨σ, (spanning_cycle_iff σ).mpr ⟨fun x ↦ expected_routing_supported P hp hp' h x _
    (by simpa [hσ.2] using hp), hσ.1⟩, hσ⟩, fun x i ↦ ?_⟩
  have hl := defect_loss_le_entry _ hc x i
  have hh := entry_le_first_hit _ hp hp' h x i
  have he' : defectLoss (openProfile P) x i = A.firstHit x i := by
    by_cases hi : x = i
    · simp [hi, defectLoss, mass_defect]
    · exact he x i hi
  exact ⟨hl.antisymm (hh.trans_eq he'.symm), hh.antisymm (he'.symm.trans_le hl)⟩

/-- At the additive threshold all entries in the loss and first-hit inequalities coincide. -/
theorem adaptive_additive_rigidity (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : Nash (openProfile P) b c) (hb : 0 < b) (hT : c / b = threshold n p) :
    AdaptiveSaturation P (expectedRouting (openProfile P) hp hp' h) := by
  let A := expectedRouting (openProfile P) hp hp' h
  obtain ⟨σ, hσ⟩ := (A.additive_critical_iff (by simpa using hn)).mp fun i ↦ by
    rw [Fintype.card_fin, ← hT]
    exact adaptive_cost_le_exposure _ hp hp' h hc hN hb i
  apply saturation_of_loss P hp hp' h hc σ hσ
  intro x i hi
  have hle (y) := (defect_loss_le_entry _ hc y i).trans (entry_le_first_hit _ hp hp' h y i)
  have hs := cost_le_defect_loss _ hc hN hb i
  have he : A.exposure i = c / b := by simpa [hT] using A.exposure_of_on_cycle hσ i
  exact (sum_eq_sum_iff_of_le (fun y (_ : y ∈ univ.erase i) ↦ hle y)).mp
    ((sum_le_sum fun y _ ↦ hle y).antisymm (he.trans_le hs)) x (mem_erase.mpr ⟨hi, mem_univ x⟩)

/-- At the unanimity threshold all no-loss factors are positive, so equality in their
product forces entrywise equality under the constant-defection test. -/
theorem adaptive_unanimity_rigidity (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hN : UnanimityNash (openProfile P) b c) (hb : 0 < b) (hU : c / b = unanimityThreshold n p) :
    AdaptiveSaturation P (expectedRouting (openProfile P) hp hp' h) := by
  let A := expectedRouting (openProfile P) hp hp' h
  obtain ⟨σ, hσ⟩ := (A.critical_unanimity_iff (by simpa using hn)).mp fun i ↦ by
    rw [Fintype.card_fin, ← hU]
    exact adaptive_cost_le_unanimity_price _ hp hp' h hc hN hb i
  apply saturation_of_loss P hp hp' h hc σ hσ
  intro x i hi
  have hle (y) := (defect_loss_le_entry _ hc y i).trans (entry_le_first_hit _ hp hp' h y i)
  refine (hle x).antisymm (le_of_not_gt fun hlt ↦ ?_)
  have hpos (y) (hy : y ∈ univ.erase i) : 0 < 1 - A.firstHit y i := by
    rw [sub_pos, A.first_hit_of_ne (ne_of_mem_erase hy)]
    exact (by simpa using A.weighted_le y zero_le_one (fun j ↦ (A.first_hit_mem j i).2) :
      ∑ j, A.weight y j * A.firstHit j i ≤ p).trans_lt hp'
  have hprod := prod_lt_prod₀ hpos (fun y _ ↦ sub_le_sub_left (hle y) 1)
    ⟨x, mem_erase.mpr ⟨hi, mem_univ x⟩, sub_lt_sub_left hlt 1⟩
  have he := A.unanimity_price_on_cycle hσ i
  rw [Fintype.card_fin, ← hU, Routing.unanimityPrice] at he
  linarith [unanimity_cost_le_defect_loss _ hc hN hb i]

end ProgramEquilibrium
