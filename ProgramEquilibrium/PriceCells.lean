module

public import ProgramEquilibrium.PriceResidual

/-! # Covering a product of row simplices by bisection -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset

abbrev realMenu (r : Menu ℚ) : Menu ℝ := fun x y j ↦ (r x y j : ℝ)

def Represents (opts : V → Finset V) (r : Menu ℚ) (W : Rows ℝ) : Prop :=
  ∃ w : V → V → ℝ, (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y ∈ opts x, w x y = 1) ∧
    W = mixed opts w (realMenu r)

/-- Replace endpoint a by its midpoint with b in row k. -/
def bisect (r : Menu ℚ) (k a b : V) : Menu ℚ := fun x y j ↦
  if x = k ∧ y = a then (r k a j + r k b j)/2 else r x y j

private theorem sum_pair_eq (s : Finset V) {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    {f g : V → ℝ} (hpair : f a + f b = g a + g b) (hrest : ∀ j, j ≠ a → j ≠ b → f j = g j) :
    ∑ j ∈ s, f j = ∑ j ∈ s, g j := by
  have hmem := mem_erase.mpr ⟨hab.symm,hb⟩
  have he : ∑ j ∈ (s.erase a).erase b, f j = ∑ j ∈ (s.erase a).erase b, g j :=
    sum_congr rfl fun j hj ↦ hrest j (ne_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
  linarith [sum_erase_add s f ha, sum_erase_add s g ha,
    sum_erase_add (s.erase a) f hmem, sum_erase_add (s.erase a) g hmem]

private theorem represents_half {opts : V → Finset V} {r : Menu ℚ} (w : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hn : ∀ x, ∑ y ∈ opts x, w x y = 1)
    {k a b : V} (ha : a ∈ opts k) (hb : b ∈ opts k) (hab : a ≠ b) (hle : w k a ≤ w k b) :
    Represents opts (bisect r k a b) (mixed opts w (realMenu r)) := by
  let u := fun x y ↦ if x = k ∧ y = a then 2*w k a
    else if x = k ∧ y = b then w k b-w k a else w x y
  refine ⟨u, fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp only [u]; split_ifs <;> first | exact mul_nonneg (by norm_num) (hw k a) | exact sub_nonneg.mpr hle | exact hw _ _
  · by_cases hx : x = k
    · subst x
      apply Eq.trans _ (hn k)
      apply sum_pair_eq _ ha hb hab
      · simp [u,hab.symm]; ring
      · intro j hja hjb; simp [u,hja,hjb]
    · simpa [u,hx] using hn x
  · funext x j
    by_cases hx : x = k
    · subst x
      apply sum_pair_eq _ ha hb hab
      · simp [realMenu,bisect,u,hab.symm]; ring
      · intro z hza hzb; simp [realMenu,bisect,u,hza,hzb]
    · simp [mixed,realMenu,bisect,u,hx]

theorem represents_bisect {opts : V → Finset V} {r : Menu ℚ} {W : Rows ℝ}
    (h : Represents opts r W) {k a b : V} (ha : a ∈ opts k) (hb : b ∈ opts k) (hab : a ≠ b) :
    Represents opts (bisect r k a b) W ∨ Represents opts (bisect r k b a) W := by
  obtain ⟨w,hw,hn,rfl⟩ := h
  rcases le_total (w k a) (w k b) with hh|hh
  · exact Or.inl (represents_half w hw hn ha hb hab hh)
  · exact Or.inr (represents_half w hw hn hb ha hab.symm hh)

end ProgramEquilibrium.FourCensus
