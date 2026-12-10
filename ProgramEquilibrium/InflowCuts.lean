module

public import ProgramEquilibrium.RoutingReduction
import Mathlib.Combinatorics.Hall.Basic

/-! # The binding Hall cut at small budgets -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
variable {n : ℕ}

open Classical in
/-- The callers with an allowed non-self arc into a target set. -/
noncomputable def incomingCallers (G : Network n) (s : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x ↦ ∃ i ∈ s, x ≠ i ∧ G x i

private theorem in_callers {G : Network n} {s : Finset (Fin n)} {x : Fin n} :
    x ∈ incomingCallers G s ↔ ∃ i ∈ s, x ≠ i ∧ G x i := by classical simp [incomingCallers]

private theorem cut_needed (G : Network n) (w : Fin n → Fin n → ℝ) (hw : ∀ x j, 0 ≤ w x j)
    (hr : ∀ x, ∑ j, w x j ≤ 1) (hg : ∀ x j, 0 < w x j → G x j)
    {r : ℝ} (hc : ∀ i, r ≤ ∑ x ∈ univ.erase i, w x i) (s : Finset (Fin n)) :
    s.card*r ≤ (incomingCallers G s).card := by
  classical
  let B x i := if x=i then 0 else w x i
  have hcol (i) : ∑ x, B x i = ∑ x ∈ univ.erase i, w x i := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [B, ↓reduceIte, add_zero]
    exact sum_congr rfl fun _ hx ↦ ite_eq_right (ne_of_mem_erase hx)
  calc
    _ = ∑ _ ∈ s, r := by simp
    _ ≤ ∑ i ∈ s, ∑ x, B x i := sum_le_sum fun i _ ↦ (hc i).trans_eq (hcol i).symm
    _ = ∑ x, ∑ i ∈ s, B x i := sum_comm
    _ ≤ ∑ x : Fin n, if x ∈ incomingCallers G s then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      split_ifs with h
      · exact ((sum_le_sum (f := B x) (g := w x) fun i _ ↦ by
          dsimp [B]; split <;> first | rfl | exact hw _ _).trans
          (sum_le_univ_sum_of_nonneg (fun j ↦ hw x j))).trans (hr x)
      · exact le_of_eq (sum_eq_zero fun i hi ↦ by
          dsimp [B]
          split_ifs with hxi
          · rfl
          · exact (not_lt.mp fun hp ↦ h (in_callers.mpr ⟨i,hi,hxi,hg x i hp⟩)).antisymm (hw x i))
    _ = _ := by simp

private theorem cut_flow (G : Network n) (a b : ℕ) (hb : 0 < b)
    (hall : ∀ s, s.card*a ≤ (incomingCallers G s).card*b) :
    ∃ w : Fin n → Fin n → ℝ, (∀ x j, 0 ≤ w x j) ∧ (∀ x, ∑ j, w x j ≤ 1) ∧
      (∀ x j, 0 < w x j → G x j) ∧ ∀ i, (a:ℝ)/b ≤ ∑ x ∈ univ.erase i, w x i := by
  classical
  let edge (j : Fin n × Fin a) (x : Fin n × Fin b) := x.1 ≠ j.1 ∧ G x.1 j.1
  have hmatch : ∀ S : Finset (Fin n × Fin a), S.card ≤
      (univ.filter fun x ↦ ∃ j ∈ S, edge j x).card := by
    intro S
    let s := S.image Prod.fst
    have he : (univ.filter fun x ↦ ∃ j ∈ S, edge j x) = incomingCallers G s ×ˢ univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true, in_callers]
      constructor
      · rintro ⟨j,hj,h⟩
        exact ⟨j.1,mem_image_of_mem _ hj,h⟩
      · rintro ⟨i,hi,h⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact ⟨j,hj,h⟩
    have hsub : S ⊆ s ×ˢ (univ : Finset (Fin a)) :=
      fun j hj ↦ mem_product.mpr ⟨mem_image_of_mem _ hj,mem_univ _⟩
    rw [he, card_product, card_univ, Fintype.card_fin]
    exact (card_le_card hsub).trans (by simpa [card_product] using hall s)
  obtain ⟨f,hf,hg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp hmatch
  let cnt (x i : Fin n) := (univ.filter fun k : Fin a ↦ (f (i,k)).1 = x).card
  have row (x) : ∑ i, cnt x i ≤ b := by
    let t := univ.filter fun j : Fin n × Fin a ↦ (f j).1 = x
    have he : ∑ i, cnt x i = t.card := by
      simp only [t,cnt,card_filter]
      rw [Fintype.sum_prod_type]
    rw [he, ← card_image_of_injective t hf]
    have hsub : t.image f ⊆ {x} ×ˢ (univ : Finset (Fin b)) := by
      rintro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hj).2,mem_univ _⟩
    simpa using card_le_card hsub
  have pos {x i} (h : 0 < cnt x i) : x≠i ∧ G x i := by
    obtain ⟨k,hk⟩ := card_pos.mp h
    have h : (f (i,k)).1 ≠ i ∧ G (f (i,k)).1 i := hg (i,k)
    rwa [(mem_filter.mp hk).2] at h
  have col (i) : ∑ x ∈ univ.erase i, cnt x i = a := by
    have hd : cnt i i = 0 := Nat.eq_zero_of_not_pos fun h ↦ (pos h).1 rfl
    have he : ∑ x, cnt x i = a := by
      simp only [cnt,card_filter]
      rw [sum_comm]
      simp
    rw [← sum_erase_add _ _ (mem_univ i), hd, add_zero] at he
    exact he
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  refine ⟨fun x i ↦ cnt x i / (b:ℝ),fun x i ↦ by positivity,fun x ↦ ?_,fun x i h ↦ ?_,fun i ↦ ?_⟩
  · rw [← sum_div, div_le_one hb', ← Nat.cast_sum]
    exact_mod_cast row x
  · exact (pos (by exact_mod_cast (div_pos_iff_of_pos_right hb').mp h)).2
  · rw [← sum_div, ← Nat.cast_sum, col]

/-- The small-budget coefficient is the least ratio of eligible callers to targets.
A minimizing cut attains the ratio, and cloned Hall matching realizes the optimal flow. -/
theorem unit_inflow_eq_cut [Nonempty (Fin n)] (G : Network n) :
    ∃ s : Finset (Fin n), s.Nonempty ∧
      unitInflow G = (incomingCallers G s).card/(s.card:ℝ) ∧
      ∀ t : Finset (Fin n), t.Nonempty →
        (incomingCallers G s).card/(s.card:ℝ) ≤ (incomingCallers G t).card/(t.card:ℝ) := by
  classical
  let ratio (s : Finset (Fin n)) := (incomingCallers G s).card/(s.card:ℝ)
  let sets := univ.erase (∅ : Finset (Fin n))
  have hne : sets.Nonempty := ⟨univ,mem_erase.mpr ⟨univ_nonempty.ne_empty,mem_univ _⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image sets ratio hne
  have hs' := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs)
  have hm (t : Finset (Fin n)) (ht : t.Nonempty) : ratio s ≤ ratio t :=
    hmin t (mem_erase.mpr ⟨ht.ne_empty,mem_univ _⟩)
  have hb : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs'
  obtain ⟨w,hw,hr,hg,hc⟩ := cut_flow G (incomingCallers G s).card s.card (card_pos.mpr hs') (by
    intro t
    rcases t.eq_empty_or_nonempty with rfl|ht
    · simp
    · have h := (div_le_div_iff₀ hb (by exact_mod_cast card_pos.mpr ht)).mp (hm t ht)
      exact_mod_cast (by linarith only [h] :
        (t.card:ℝ)*(incomingCallers G s).card ≤ (incomingCallers G t).card*(s.card:ℝ)))
  let X := {r : ℝ | ∃ v : Fin n → Fin n → ℝ, (∀ x j, 0 ≤ v x j) ∧ (∀ x, ∑ j, v x j ≤ 1) ∧
    (∀ x j, 0 < v x j → G x j) ∧ ∀ i, r ≤ ∑ x ∈ univ.erase i, v x i}
  have hmem : ratio s ∈ X := ⟨w,hw,hr,hg,hc⟩
  have hub (r) (hr : r ∈ X) : r ≤ ratio s := by
    obtain ⟨v,hv,hr,hg,hc⟩ := hr
    exact (le_div_iff₀ hb).mpr (by simpa only [mul_comm r] using cut_needed G v hv hr hg hc s)
  exact ⟨s,hs', (csSup_le ⟨_,hmem⟩ hub).antisymm (le_csSup ⟨ratio s, fun r h ↦ hub r h⟩ hmem),hm⟩

end ProgramEquilibrium
