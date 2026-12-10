module

public import ProgramEquilibrium.AdaptivePrice

/-! # The price of two disjoint equal cycles -/

@[expose] public section
namespace ProgramEquilibrium.Routing
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}

/-- Run the same routing on two isolated copies of the vertex set. -/
def twoCopies (Q : Routing V p) : Routing (Bool × V) p where
  weight x y := if x.1 = y.1 then Q.weight x.2 y.2 else 0
  nonneg x y := by split <;> simp [Q.nonneg]
  row_le := by
    rintro ⟨k,x⟩
    cases k <;> simpa [Fintype.sum_prod_type, Fintype.sum_bool] using Q.row_le x
  positive := Q.positive
  lt_one := Q.lt_one

theorem first_hit_two_copies (Q : Routing V p) (x i : Bool × V) :
    Q.twoCopies.firstHit x i = if x.1 = i.1 then Q.firstHit x.2 i.2 else 0 := by
  apply Eq.symm
  apply congrFun (Q.twoCopies.first_hit_unique i _ ?_) x
  funext y
  obtain ⟨a,y⟩ := y
  obtain ⟨b,i⟩ := i
  cases a <;> cases b <;>
    simp [hitStep, twoCopies, Fintype.sum_prod_type, ← Q.first_hit_eq]

theorem exposure_two_copies (Q : Routing V p) (i : Bool × V) :
    Q.twoCopies.exposure i = Q.exposure i.2 := by
  simp only [exposure, sum_erase_eq_sub (mem_univ _), first_hit_self]
  obtain ⟨a,i⟩ := i
  cases a <;> simp [first_hit_two_copies, Fintype.sum_prod_type]

/-- On two disjoint copies of a spanning cycle the graph price equals the single-copy
threshold. Thus at fixed budget the deficit for 2m vertices is at most p^m/(1-p). -/
theorem two_cycles_price [Nonempty V] (σ : Equiv.Perm V) (hσ : σ.IsCycleOn Set.univ)
    (hp : 0 < p) (hp' : p < 1) :
    graphValue (fun x y : Bool × V ↦ x.1 = y.1 ∧ y.2 = σ x.2) p leastExposure =
      threshold (Fintype.card V) p := by
  classical
  let G (x y : Bool × V) := x.1 = y.1 ∧ y.2 = σ x.2
  let B : Routing V p := {
    weight x y := if y = σ x then p else 0
    nonneg x y := by split <;> positivity
    row_le x := by simp
    positive := hp
    lt_one := hp' }
  have hB : B.OnCycle σ := ⟨hσ, fun _ _ ↦ rfl⟩
  have he (i) : B.twoCopies.exposure i = threshold (Fintype.card V) p :=
    (exposure_two_copies B i).trans (B.exposure_of_on_cycle hB _)
  obtain ⟨Q,hQ,hv,hmax⟩ := graph_value_attained G hp hp' _ continuous_least_exposure
  have hfull (x y) : B.twoCopies.weight x y = if G x y then p else 0 := by
    simp only [twoCopies,B,G]; split_ifs <;> grind
  have hsup (x y) : Q.weight x y ≤ B.twoCopies.weight x y := by
    rw [hfull]
    split_ifs with h
    · exact (single_le_sum (f := Q.weight x) (fun j _ ↦ Q.nonneg x j) (mem_univ y)).trans (Q.row_le x)
    · exact le_of_not_gt fun hpos ↦ h (hQ _ _ hpos)
  refine le_antisymm ?_ ?_
  · let i : Bool × V := Classical.arbitrary _
    calc
      graphValue G p leastExposure ≤ Q.exposure i := hv.trans_le (inf'_le _ (mem_univ i))
      _ ≤ B.twoCopies.exposure i := sum_le_sum fun x _ ↦ B.twoCopies.first_hit_mono Q hsup x i
      _ = _ := he i
  · apply le_trans _ (hmax B.twoCopies ?_)
    · exact le_inf' univ_nonempty _ fun i _ ↦ (he i).ge
    · intro x y hpos
      by_contra h
      simp [hfull,h] at hpos

end ProgramEquilibrium.Routing
