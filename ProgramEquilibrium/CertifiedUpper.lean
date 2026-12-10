module

public import ProgramEquilibrium.PriceChecker

/-! # From checked rational simplex certificates to upper bounds on the graph price -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset Matrix

/-- At each corner the row spends one half on the selected neighbor, or stops on an empty row. -/
def rootMenu (g : ℕ) : Menu ℚ := fun x y j ↦ if y = j ∧ edge g x y then 1/2 else 0

private theorem extend_rows (g : ℕ) (cs : Choices) (hne : ∀ x, (options cs x).Nonempty)
    (hcs : ∀ x j, edge g x j → j ∈ options cs x) (Q : Routing V (1/2 : ℝ))
    (hG : ∀ x j, 0 < Q.weight x j → network g x j) :
    ∃ B : Routing V (1/2 : ℝ), Represents (options cs) (rootMenu g) B.weight ∧
      ∀ x j, Q.weight x j ≤ B.weight x j := by
  choose f hf using hne
  let opts := options cs
  let spare := fun x ↦ 1 - ∑ j ∈ opts x, 2*Q.weight x j
  have hsp (x) : 0 ≤ spare x := by
    have hh := (sum_le_univ_sum_of_nonneg (fun j ↦ Q.nonneg x j) (s := opts x)).trans (Q.row_le x)
    dsimp [spare]
    rw [← mul_sum]; linarith
  let w := fun x y ↦ 2*Q.weight x y + if y = f x then spare x else 0
  have hw (x y) : 0 ≤ w x y := by
    dsimp [w]; split_ifs <;> linarith [Q.nonneg x y,hsp x]
  have hn (x) : ∑ y ∈ opts x, w x y = 1 := by simp [w,sum_add_distrib,hf,opts,spare]
  let rows := mixed opts w (realMenu (rootMenu g))
  have hr (x j) : rows x j = if j ∈ opts x ∧ edge g x j then w x j * (1/2) else 0 := by
    dsimp [rows,mixed,realMenu,rootMenu]
    by_cases h : edge g x j <;> simp [ite_and, mul_ite, apply_ite (fun r : ℚ ↦ (r : ℝ)), h]
  let B : Routing V (1/2 : ℝ) := {
    weight := rows
    positive := by norm_num
    lt_one := by norm_num
    nonneg := fun x j ↦ by rw [hr]; split_ifs <;> first | exact mul_nonneg (hw x j) (by norm_num) | rfl
    row_le := fun x ↦ by
      simp_rw [hr]
      calc
        _ ≤ ∑ j, if j ∈ opts x then w x j * (1/2) else 0 := by
          apply sum_le_sum; intro j _; split_ifs <;> first | exact mul_nonneg (hw x j) (by norm_num) | rfl | tauto
        _ = 1/2 := by simp [← sum_mul,hn] }
  refine ⟨B,⟨w,hw,hn,rfl⟩,fun x j ↦ ?_⟩
  change _ ≤ rows x j
  rw [hr]
  by_cases hp : 0 < Q.weight x j
  · have he := hG x j hp
    rw [ite_eq_left ⟨hcs x j he, he⟩]
    dsimp only [w]
    split_ifs <;> linarith [hsp x]
  · exact (le_of_not_gt hp).trans (by split_ifs <;> first | exact mul_nonneg (hw x j) (by norm_num) | rfl)

/-- Soundness of a certificate for a tabulated upper endpoint, quantified over all real routings. -/
theorem price_upper_of_check (g : ℕ) (cs : Choices) (u : ℚ) (cert : Cert)
    (hne : ∀ x, (options cs x).Nonempty) (hcs : ∀ x j, edge g x j → j ∈ options cs x)
    (hd : positiveCorners cs (rootMenu g)) (hc : cert.check cs u (rootMenu g)) :
    price g ≤ (u : ℝ) := by
  obtain ⟨Q,hG,he,_⟩ := Routing.graph_value_attained (network g) (p := (1/2 : ℝ))
    (by norm_num) (by norm_num) _ Routing.continuous_least_exposure
  obtain ⟨B,hr,hb⟩ := extend_rows g cs hne hcs Q hG
  obtain ⟨i,hi⟩ := cert.sound cs u (rootMenu g) _ hr hc
  rw [residual_eq] at hi
  have hd' := det_pos_of_represents hr hd i
  have hup : B.exposure i ≤ (u : ℝ) := by by_contra! hh; exact hi.not_gt (mul_pos hd' (sub_pos.mpr hh))
  rw [price,graphPrice,he]
  exact (inf'_le (fun x ↦ Q.exposure x) (mem_univ i)).trans
    ((sum_le_sum fun x _ ↦ B.first_hit_mono Q hb x i).trans hup)

end ProgramEquilibrium.FourCensus
