module

public import ProgramEquilibrium.PriceCells

/-! # Soundness of a row-bisection certificate for a price upper bound -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset Matrix

abbrev Choices := V → List V
def options (cs : Choices) : V → Finset V := fun x ↦ (cs x).toFinset

def allCorners (cs : Choices) (ok : (V → V) → Bool) : Bool :=
  (cs 0).all fun a ↦ (cs 1).all fun b ↦ (cs 2).all fun c ↦ (cs 3).all fun d ↦ ok ![a,b,c,d]

theorem all_corners_spec {cs : Choices} {ok : (V → V) → Bool} (h : allCorners cs ok)
    {f : V → V} (hf : f ∈ Fintype.piFinset (options cs)) : ok f := by
  simp only [allCorners,List.all_eq_true] at h
  have hm (x : V) : f x ∈ cs x := List.mem_toFinset.mp ((Fintype.mem_piFinset.mp hf) x)
  have he : f = ![f 0,f 1,f 2,f 3] := by funext x; fin_cases x <;> rfl
  rw [he]
  exact h _ (hm 0) _ (hm 1) _ (hm 2) _ (hm 3)

private theorem cast_det (A : Matrix V V ℚ) : ((det4 A : ℚ) : ℝ) = (A.map (↑)).det := by
  rw [det4_eq]
  exact (Rat.castHom ℝ).map_det A

private theorem cast_system (r : Menu ℚ) (f : V → V) (i : V) :
    ((det4 (system (corner r f) i) : ℚ) : ℝ) = (system (corner (realMenu r) f) i).det := by
  rw [cast_det]
  congr 1
  ext x j
  by_cases h : x = j <;> by_cases e : x = i <;> simp [system,corner,realMenu,Matrix.map_apply,h,e] <;> split_ifs <;> norm_num

private theorem cast_residual (r : Menu ℚ) (f : V → V) (u : ℚ) (i : V) :
    ((residual (corner r f) u i : ℚ) : ℝ) = residual (corner (realMenu r) f) (u : ℝ) i := by
  simp only [residual, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, cast_system]
  simp only [det4_eq]
  congr 1
  apply sum_congr rfl
  intro x _
  change (Rat.castHom ℝ) _ = _
  rw [(Rat.castHom ℝ).map_det]
  congr 1
  ext a b
  by_cases he : b = x <;> by_cases hi : a = i <;> by_cases hj : a = b <;>
    simp [system,corner,realMenu,rhs, Matrix.map_apply,he,hi,hj] <;> split_ifs <;> norm_num

def positiveCorners (cs : Choices) (r : Menu ℚ) :=
  allCorners cs fun f ↦ decide (∀ i, 0 < det4 (system (corner r f) i))

theorem det_pos_of_represents {cs : Choices} {r : Menu ℚ} {W : Rows ℝ}
    (h : Represents (options cs) r W) (hd : positiveCorners cs r) (i : V) :
    0 < (system W i).det := by
  obtain ⟨w,hw,hn,rfl⟩ := h
  rw [system_det_mix _ _ hn]
  have hn' : ∑ f ∈ Fintype.piFinset (options cs), ∏ x, w x (f x) = 1 := by
    rw [← prod_univ_sum]; simp [hn]
  have hp f (hf : f ∈ Fintype.piFinset (options cs)) :
      0 < (system (corner (realMenu r) f) i).det := by
    rw [← cast_system]
    exact_mod_cast (of_decide_eq_true (all_corners_spec hd hf) i)
  have hw' (f : V → V) : 0 ≤ ∏ x, w x (f x) := prod_nonneg fun _ _ ↦ hw _ _
  obtain ⟨f,hf,hpos⟩ : ∃ f ∈ Fintype.piFinset (options cs), 0 < ∏ x, w x (f x) := by
    by_contra! hh
    linarith [sum_nonpos hh]
  exact sum_pos' (fun f hf ↦ mul_nonneg (hw' _) (hp f hf).le) ⟨f,hf,mul_pos hpos (hp f hf)⟩

inductive Cert where
  | leaf (w : V → ℕ)
  | split (k a b : V) (left right : Cert)

/-- At each leaf the nonnegative separator excludes simultaneous positive price residuals.
Each internal node covers its parent by replacing one of two endpoints by their midpoint. -/
def Cert.check (cs : Choices) (u : ℚ) (r : Menu ℚ) : Cert → Bool
  | .leaf w => decide (0 < ∑ i, w i) && allCorners cs fun f ↦
      decide (∑ i, (w i : ℚ) * residual (corner r f) u i ≤ 0)
  | .split k a b l h => (a ∈ cs k && b ∈ cs k && a != b) &&
      l.check cs u (bisect r k a b) && h.check cs u (bisect r k b a)

theorem Cert.sound (cert : Cert) (cs : Choices) (u : ℚ) (r : Menu ℚ) (W : Rows ℝ)
    (h : Represents (options cs) r W) (hv : cert.check cs u r) : ∃ i, residual W (u : ℝ) i ≤ 0 := by
  induction cert generalizing r with
  | split k a b l h ihl ihr =>
    simp only [Cert.check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hv
    obtain ⟨⟨⟨⟨ha,hb⟩,hab⟩,hl⟩,hh⟩ := hv
    rcases represents_bisect h (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) hab with h'|h'
    · exact ihl _ h' hl
    · exact ihr _ h' hh
  | leaf coeff =>
    obtain ⟨w,hw,hn,rfl⟩ := h
    simp only [Cert.check,Bool.and_eq_true,decide_eq_true_eq] at hv
    by_contra! hpos
    obtain ⟨i,hi⟩ : ∃ i, 0 < coeff i := by
      by_contra! hh
      have := sum_nonpos (s := univ) (fun i _ ↦ hh i)
      omega
    have hplus : 0 < ∑ j, (coeff j : ℝ) * residual (mixed (options cs) w (realMenu r)) (u : ℝ) j :=
      sum_pos' (fun j _ ↦ mul_nonneg (by positivity) (hpos j).le)
        ⟨i,mem_univ i,mul_pos (by exact_mod_cast hi) (hpos i)⟩
    simp only [residual_mix _ _ hn, mul_sum] at hplus
    rw [sum_comm] at hplus
    apply hplus.not_ge (sum_nonpos ?_)
    intro f hf
    simp only [mul_left_comm (coeff _ : ℝ) (∏ _, _), ← mul_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun _ _ ↦ hw _ _)
    have hh := of_decide_eq_true (all_corners_spec hv.2 hf)
    simp only [← cast_residual]
    exact_mod_cast hh

end ProgramEquilibrium.FourCensus
