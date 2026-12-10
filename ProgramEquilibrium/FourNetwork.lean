module

public import ProgramEquilibrium.FourPriceBound
import Mathlib.Data.Nat.BinaryRec

/-! # Applying the certified ceiling to a supplied four-player call graph -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k+1, f => Nat.bit (f 0) (pack k fun j ↦ f (j+1))

theorem pack_lt (k : ℕ) (f : ℕ → Bool) : pack k f < 2^k := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    have h := ih (fun j ↦ f (j+1))
    simp only [pack, pow_succ]
    cases he : f 0 <;> simp [Nat.bit] <;> omega

private theorem pack_bit (k j : ℕ) (hj : j < k) (f : ℕ → Bool) :
    (pack k f).testBit j = f j := by
  induction k generalizing f j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero ..
    | succ j => exact (Nat.testBit_bit_succ ..).trans (ih j (by omega) _)

open Classical in
/-- Read off the twelve off-diagonal adjacencies in the order used by the census. -/
noncomputable def encode (G : Network 4) : Fin 4096 :=
  let f (k : ℕ) := decide (G (Fin.ofNat 4 (k/3)) (Fin.ofNat 4 (k%3 + if k%3 < k/3 then 0 else 1)))
  ⟨pack 12 f, pack_lt 12 f⟩

/-- Decoding the census mask recovers the supplied loopless edge relation. -/
theorem network_encode (G : Network 4) (hg : ∀ i, ¬ G i i) : network (encode G) = G := by
  classical
  funext x j
  apply propext
  by_cases he : x = j
  · subst j; simp [network, edge, hg]
  · simp only [network, edge, bne_iff_ne.mpr he, Bool.true_and, encode]
    have hi : 3*x.val + (if j < x then j.val else j.val-1) < 12 := by split <;> omega
    rw [pack_bit _ _ hi]
    fin_cases x <;> fin_cases j <;> first | contradiction | exact decide_eq_true_iff

/-- Every loopless non-Hamiltonian four-player graph satisfies the certified additive ceiling. -/
theorem adaptive_cost_le_of_loopless {G : Network 4} (hg : ∀ i, ¬ G i i)
    (hG : ¬ ∃ σ, SpanningCycle G σ) (P : Profile G) {b c : ℝ} (hb : 0 < b)
    (h : ExpectedBudget (openProfile P) (1/2)) (hc : Cooperates (openProfile P))
    (hn : Nash (openProfile P) b c) : c/b ≤ 58661/100000 := by
  obtain ⟨g, rfl⟩ : ∃ g : Fin 4096, network g = G := ⟨_,network_encode G hg⟩
  exact adaptive_cost_le g hG P hb h hc hn

end ProgramEquilibrium.FourCensus
