module

public import ProgramEquilibrium.CopyCycle

/-! # Four-vertex loopless digraph census in lexicographic arc order -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Function Finset

/-- The 12 non-loop arcs occupy consecutive three-bit rows in the mask. -/
def edge (g : ℕ) (x y : Fin 4) : Bool :=
  x != y && g.testBit (3*x.val + (if y < x then y.val else y.val-1))

def network (g : ℕ) : Network 4 := fun x y ↦ edge g x y = true

def successors : List (Fin 4 → Fin 4) :=
  [![1,2,3,0], ![1,3,0,2], ![2,3,1,0], ![2,0,3,1], ![3,2,0,1], ![3,0,1,2]]

private def visits (f : Fin 4 → Fin 4) : Prop :=
  ∀ x y : Fin 4, ∃ k : Fin 4, f^[k.val] x = y

private instance (f : Fin 4 → Fin 4) : Decidable (visits f) := inferInstanceAs
  (Decidable (∀ x y : Fin 4, ∃ k : Fin 4, f^[k.val] x = y))

private theorem visits_iff (f : Fin 4 → Fin 4) : visits f ↔ f ∈ successors := by
  have all : ∀ a b c d : Fin 4, visits ![a,b,c,d] ↔ ![a,b,c,d] ∈ successors := by decide +kernel
  have he : f = ![f 0,f 1,f 2,f 3] := by funext x; fin_cases x <;> rfl
  exact he ▸ all (f 0) (f 1) (f 2) (f 3)

def hasCycle (g : ℕ) : Bool := successors.any fun f ↦
  edge g 0 (f 0) && edge g 1 (f 1) && edge g 2 (f 2) && edge g 3 (f 3)

/-- The mask test recognizes exactly the game's spanning-cycle predicate. -/
theorem has_cycle_iff (g : ℕ) : hasCycle g ↔ ∃ σ, SpanningCycle (network g) σ := by
  simp only [hasCycle, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨f,hf,⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩
    have hv := (visits_iff f).mpr hf
    have sur : Surjective f := by
      intro x
      obtain ⟨k,hk⟩ := hv (f x) x
      exact ⟨f^[k.val] x,(iterate_succ_apply' f k.val x).symm.trans hk⟩
    refine ⟨Equiv.ofBijective f sur.bijective_of_finite, fun x ↦ ?_,fun x y ↦ ?_⟩
    · fin_cases x <;> assumption
    · obtain ⟨k,hk⟩ := hv x y
      exact ⟨k.val,hk⟩
  · rintro ⟨σ,hσ⟩
    have hcy : σ.IsCycleOn (↑(univ : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using ((spanning_cycle_iff σ).mp hσ).2
    refine ⟨σ, (visits_iff _).mp (fun x y ↦ ?_), ⟨⟨hσ.1 0,hσ.1 1⟩,hσ.1 2⟩,hσ.1 3⟩
    obtain ⟨k,hk,hpow⟩ := hcy.exists_pow_eq (mem_univ x) (mem_univ y)
    exact ⟨⟨k,by simpa using hk⟩,hpow⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
/-- Among the 4096 labelled loopless digraph masks exactly 1194 contain a spanning cycle. -/
theorem labelled_census : (List.range 4096).countP hasCycle = 1194 ∧
    4096 - (List.range 4096).countP hasCycle = 2902 := by decide +kernel

end ProgramEquilibrium.FourCensus
