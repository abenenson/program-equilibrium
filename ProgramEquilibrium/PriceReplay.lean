module

public import ProgramEquilibrium.CertifiedUpper

/-! # Exact integer replay of the midpoint certificates -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset Matrix Function

private theorem det_mid (A B C : Matrix V V ℚ) (k : V)
    (hr : ∀ j, 2*C k j = A k j + B k j)
    (ho : ∀ x, x ≠ k → ∀ j, C x j = A x j ∧ B x j = A x j) :
    2*C.det = A.det+B.det := by
  have h₁ : C.updateRow k ((2 : ℚ) • C k) = A.updateRow k (A k+B k) := by
    ext x j
    by_cases hx : x = k
    · subst x; simpa using hr j
    · simpa [hx] using (ho x hx j).1
  have h₂ : A.updateRow k (B k) = B := by
    ext x j
    by_cases hx : x = k
    · subst x; simp
    · simpa [hx] using (ho x hx j).2.symm
  have he := congrArg Matrix.det h₁
  simpa only [det_updateRow_smul, det_updateRow_add, updateRow_eq_self, h₂, smul_eq_mul] using he

private theorem residual_mid (r : Menu ℚ) (u : ℚ) (k a b : V) (f : V → V) (h : f k = a) (i : V) :
    2*residual (corner (bisect r k a b) f) u i = residual (corner r f) u i +
      residual (corner r (update f k b)) u i := by
  let A := system (corner r f) i
  let B := system (corner r (update f k b)) i
  let C := system (corner (bisect r k a b) f) i
  have hr (j) : 2*C k j = A k j + B k j := by
    simp only [A,B,C,system,corner,bisect,h,update_self, true_and, ↓reduceIte]
    split_ifs <;> ring
  have ho (x) (hx : x ≠ k) (j) : C x j = A x j ∧ B x j = A x j := by
    simp [A,B,C,system,corner,bisect,hx]
  have hc (x) : 2 * (C.updateCol x (rhs i)).det =
      (A.updateCol x (rhs i)).det + (B.updateCol x (rhs i)).det := by
    apply det_mid _ _ _ k
    · intro j
      by_cases hj : j = x
      · subst j; simp; ring
      · simpa [hj] using hr j
    · intro z hz j
      by_cases hj : j = x
      · subst j; simp
      · simpa [hj] using ho z hz j
  simp only [residual,det4_eq, ← show A = system (corner r f) i from rfl,
    ← show B = system (corner r (update f k b)) i from rfl,
    ← show C = system (corner (bisect r k a b) f) i from rfl]
  have he := sum_congr (s₁ := univ.erase i) rfl (fun x _ ↦ hc x)
  rw [← mul_sum, sum_add_distrib] at he
  linarith only [he, congrArg (u*·) (det_mid A B C k hr ho)]

abbrev Table := (V → V) → V → ℤ

/-- Double the common scale. At the replaced endpoint the new integer residual is the
sum of its two parents, and at every other corner it is twice the old residual. -/
def child (tab : Table) (k a b : V) : Table := fun f i ↦ if f k = a then
  tab f i + tab (Function.update f k b) i else 2*tab f i

def Matches (cs : Choices) (r : Menu ℚ) (u scale : ℚ) (tab : Table) := ∀ f ∈
  Fintype.piFinset (options cs), ∀ i, (tab f i : ℚ) = scale*residual (corner r f) u i

private theorem matches_child {cs : Choices} {r : Menu ℚ} {u scale : ℚ} {tab : Table}
    (ht : Matches cs r u scale tab) {k a b : V} (hb : b ∈ cs k) :
    Matches cs (bisect r k a b) u (2*scale) (child tab k a b) := by
  intro f hf i
  by_cases he : f k = a
  · have hf' : update f k b ∈ Fintype.piFinset (options cs) := by
      apply Fintype.mem_piFinset.mpr
      intro x
      by_cases hx : x = k
      · subst x; simpa [options] using hb
      · simpa [update_of_ne hx] using Fintype.mem_piFinset.mp hf x
    simp only [child,ite_eq_left he,Int.cast_add,ht f hf i,ht _ hf' i]
    linarith only [congrArg (scale*·) (residual_mid r u k a b f he i)]
  · have hrow : corner (bisect r k a b) f = corner r f := by
      funext x j
      by_cases hx : x = k <;> simp [corner,bisect,hx,he]
    simp [child,he,hrow,ht f hf i,mul_assoc]

private theorem allCorners_iff {cs : Choices} {ok : (V → V) → Bool} :
    allCorners cs ok ↔ ∀ f ∈ Fintype.piFinset (options cs), ok f = true := by
  refine ⟨fun h _ hf ↦ all_corners_spec h hf,?_⟩
  intro h
  simp only [allCorners,List.all_eq_true]
  intro a ha b hb c hc d hd
  apply h
  apply Fintype.mem_piFinset.mpr
  intro x
  fin_cases x <;> simpa [options] using! (by first | exact ha | exact hb | exact hc | exact hd)

def Cert.replay (cs : Choices) (t : Table) : Cert → Bool
  | .leaf w => decide (0 < ∑ i, w i) && allCorners cs fun f ↦
      decide (∑ i, (w i : ℤ) * t f i ≤ 0)
  | .split k a b l h => (a ∈ cs k && b ∈ cs k && a != b) &&
      l.replay cs (child t k a b) && h.replay cs (child t k b a)

theorem Cert.check_of_replay (cert : Cert) {cs : Choices} {t : Table} {u scale : ℚ} (hs : 0 < scale)
    {r : Menu ℚ} (ht : Matches cs r u scale t) (h : cert.replay cs t) : cert.check cs u r := by
  induction cert generalizing scale r t with
  | leaf w =>
    simp only [Cert.replay,Cert.check,Bool.and_eq_true,allCorners_iff,decide_eq_true_eq] at h ⊢
    refine ⟨h.1,fun f hf ↦ ?_⟩
    have he : (∑ i, (w i : ℚ) * (t f i : ℚ)) ≤ 0 := by exact_mod_cast h.2 f hf
    simp only [ht f hf, mul_left_comm (w _ : ℚ) scale, ← mul_sum] at he
    exact le_of_not_gt fun hh ↦ he.not_gt (mul_pos hs hh)
  | split k a b l r' ihl ihr =>
    simp only [Cert.replay, Cert.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at *
    obtain ⟨⟨hh,hl⟩,hr⟩ := h
    exact ⟨⟨hh,ihl (by positivity) (matches_child ht hh.1.2) hl⟩,
      ihr (by positivity) (matches_child ht hh.1.1) hr⟩

/-- Lexicographic index of a four-row corner in the product of the given menus. -/
def cornerIndex (cs : Choices) (f : V → V) : ℕ :=
  (((cs 0).idxOf (f 0) * (cs 1).length + (cs 1).idxOf (f 1)) * (cs 2).length +
    (cs 2).idxOf (f 2)) * (cs 3).length + (cs 3).idxOf (f 3)

theorem matches_of_check {cs : Choices} {r : Menu ℚ} {u scale : ℚ} {t : Table}
    (h : allCorners cs (fun f ↦ decide (∀ i, (t f i : ℚ) = scale*residual (corner r f) u i))) :
    Matches cs r u scale t :=
  fun _ hf ↦ of_decide_eq_true (all_corners_spec h hf)

end ProgramEquilibrium.FourCensus
