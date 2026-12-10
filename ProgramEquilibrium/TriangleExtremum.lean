module

public import ProgramEquilibrium.RoutingReduction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-! # The sharp three-player price without a spanning cycle

The two competing maximal topologies are a bidirected path and a source pair
that can also call a sink. Their prices cross as the budget varies.
-/

@[expose] public section
namespace ProgramEquilibrium.TriangleExtremum
open Finset

/-- Two players call one another or a third player who makes no calls. -/
def pairSink (x y : Fin 3) : Prop := x ≠ y ∧ x ≠ 2

/-- The two leaves of a bidirected path call only its center, vertex two. -/
def path (x y : Fin 3) : Prop := x ≠ y ∧ (x = 2 ∨ y = 2)

private abbrev Supported {p : ℝ} (Q : Routing (Fin 3) p) (G : Network 3) :=
  ∀ x j, 0 < Q.weight x j → G x j

private theorem price_iff {G : Network 3} {p r : ℝ} (hp : 0 < p) (hp' : p < 1) :
    r ≤ graphPrice G p ↔ ∃ Q : Routing (Fin 3) p, Supported Q G ∧ ∀ i, r ≤ Q.exposure i := by
  obtain ⟨A,hG,he,hm⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  rw [graphPrice, he]
  exact ⟨fun hr ↦ ⟨A,hG,fun i ↦ hr.trans (inf'_le _ (mem_univ i))⟩,
    fun ⟨Q,hQ,hr⟩ ↦ (le_inf' univ_nonempty Q.exposure fun i _ ↦ hr i).trans ((hm Q hQ).trans_eq he)⟩

private theorem erase_sum {p : ℝ} (Q : Routing (Fin 3) p) (i : Fin 3) :
    Q.exposure i + 1 = Q.firstHit 0 i + Q.firstHit 1 i + Q.firstHit 2 i := by
  simp [Routing.exposure, Fin.sum_univ_three]

private theorem off {p : ℝ} (Q : Routing (Fin 3) p) {G : Network 3}
    (hg : Supported Q G) (x j : Fin 3) (he : ¬G x j) : Q.weight x j = 0 :=
  le_antisymm (not_lt.mp (fun hh ↦ he (hg x j hh))) (Q.nonneg ..)

private theorem sink_facts {p : ℝ} (Q : Routing (Fin 3) p) (hg : Supported Q pairSink) :
    Q.exposure 0 = Q.weight 1 0 ∧ Q.exposure 1 = Q.weight 0 1 ∧
    Q.exposure 2 = Q.firstHit 0 2 + Q.firstHit 1 2 ∧
    Q.firstHit 0 2 = Q.weight 0 1 * Q.firstHit 1 2 + Q.weight 0 2 ∧
    Q.firstHit 1 2 = Q.weight 1 0 * Q.firstHit 0 2 + Q.weight 1 2 := by
  have hd (x) : Q.weight x x = 0 := off Q hg x x (fun h ↦ h.1 rfl)
  have hz (j) : Q.weight 2 j = 0 := off Q hg 2 j (fun h ↦ h.2 rfl)
  have h₂ {i : Fin 3} (hi : (2:Fin 3) ≠ i) : Q.firstHit 2 i = 0 := by
    rw [Q.first_hit_of_ne hi]; simp [hz]
  have h₀₁ := Q.first_hit_of_ne (by decide : (0:Fin 3) ≠ 1)
  have h₁₀ := Q.first_hit_of_ne (by decide : (1:Fin 3) ≠ 0)
  have h₀₂ := Q.first_hit_of_ne (by decide : (0:Fin 3) ≠ 2)
  have h₁₂ := Q.first_hit_of_ne (by decide : (1:Fin 3) ≠ 2)
  simp [Fin.sum_univ_three, hd, h₂ (by decide : (2:Fin 3) ≠ 0),
    h₂ (by decide : (2:Fin 3) ≠ 1)] at h₀₁ h₁₀ h₀₂ h₁₂
  have he₀ := erase_sum Q 0
  have he₁ := erase_sum Q 1
  have he₂ := erase_sum Q 2
  simp [h₂ (by decide : (2:Fin 3) ≠ 0), h₂ (by decide : (2:Fin 3) ≠ 1)] at he₀ he₁ he₂
  exact ⟨by linarith, by linarith, by linarith, h₀₂, h₁₂⟩

/-- The exact sustainable interval on the source pair is described by a quadratic. -/
theorem pair_sink_price_iff {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 ≤ r) :
    r ≤ graphPrice pairSink p ↔ r ≤ p ∧ r*(1-r) ≤ 2*(p-r) := by
  rw [price_iff hp hp']
  constructor
  · rintro ⟨Q,hg,he⟩
    obtain ⟨e₀,e₁,e₂,f₀,f₁⟩ := sink_facts Q hg
    have ha := (he 1).trans_eq e₁
    have hb := (he 0).trans_eq e₀
    have h₀ := Q.row_le 0
    have h₁ := Q.row_le 1
    simp only [Fin.sum_univ_three] at h₀ h₁
    have hrp : r ≤ p := by linarith [Q.nonneg 0 0, Q.nonneg 0 2]
    have hh (x : Fin 3) := (Q.first_hit_mem x 2).2
    have u : Q.firstHit 0 2 ≤ p-r+r*Q.firstHit 1 2 := by
      nlinarith only [f₀, h₀, Q.nonneg 0 0, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hh 1))]
    have v : Q.firstHit 1 2 ≤ p-r+r*Q.firstHit 0 2 := by
      nlinarith only [f₁, h₁, Q.nonneg 1 1, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hh 0))]
    refine ⟨hrp, ?_⟩
    nlinarith only [u, v, mul_nonneg (sub_nonneg.mpr ((he 2).trans_eq e₂))
      (sub_nonneg.mpr (hrp.trans hp'.le))]
  · rintro ⟨hrp, hroot⟩
    let Q : Routing (Fin 3) p := {
      weight := fun x y ↦ if x=2 ∨ x=y then 0 else if y=2 then p-r else r
      nonneg := fun x y ↦ by split_ifs <;> linarith
      row_le := fun x ↦ by fin_cases x <;> norm_num [Fin.sum_univ_three]; linarith
      positive := hp
      lt_one := hp' }
    have hg : Supported Q pairSink := by
      intro x y hw
      by_contra he
      simp only [Q] at hw
      by_cases h : x=2 ∨ x=y
      · simp [h] at hw
      · exact he ⟨fun a ↦ h (Or.inr a), fun a ↦ h (Or.inl a)⟩
    obtain ⟨e₀,e₁,e₂,f₀,f₁⟩ := sink_facts Q hg
    norm_num only [Q, Fin.reduceEq, false_or, ↓reduceIte] at e₀ e₁ f₀ f₁
    refine ⟨Q, hg, fun i ↦ ?_⟩
    fin_cases i
    · exact e₀.ge
    · exact e₁.ge
    · change r ≤ Q.exposure 2
      rw [e₂]
      apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-r)
      nlinarith only [hroot,f₀,f₁]

private noncomputable def pathRoute {p u : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u)
    (hup : u ≤ p) : Routing (Fin 3) p where
  weight x j := if x=2 then if j=0 then u else if j=1 then p-u else 0
    else if j=2 then p else 0
  nonneg x j := by split_ifs <;> linarith
  row_le x := by fin_cases x <;> norm_num [Fin.sum_univ_three]
  positive := hp
  lt_one := hp'

private noncomputable def leafValue (p u : ℝ) := (1+p)*u/(1-(p-u)*p)

private theorem denom_pos {p u : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u) :
    0 < 1-(p-u)*p := by nlinarith [mul_pos hp (sub_pos.mpr hp'), mul_nonneg hu hp.le]

private theorem path_values {p u : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u) (hup : u ≤ p) :
    let Q := pathRoute hp hp' hu hup
    Q.exposure 0 = leafValue p u ∧ Q.exposure 1 = leafValue p (p-u) ∧ Q.exposure 2 = 2*p := by
  let Q := pathRoute hp hp' hu hup
  have he (x i : Fin 3) (hxi : x ≠ i) := Q.first_hit_of_ne hxi
  have h (x : Fin 3) (hx : x ≠ 2) (i : Fin 3) (hi : x ≠ i) :
      Q.firstHit x i = p*Q.firstHit 2 i := by
    rw [he x i hi]
    simp [Q, pathRoute, hx]
  have h₁₀ := h 1 (by decide) 0 (by decide)
  have h₀₁ := h 0 (by decide) 1 (by decide)
  have hc₀ := he 2 0 (by decide)
  have hc₁ := he 2 1 (by decide)
  change Q.firstHit 2 0 = _ at hc₀
  simp only [Fin.sum_univ_three, Q, pathRoute, Fin.reduceEq, ↓reduceIte, Routing.first_hit_self,
    mul_one, zero_mul, add_zero] at hc₀ hc₁
  dsimp only
  change Q.exposure 0 = _ ∧ Q.exposure 1 = _ ∧ Q.exposure 2 = _
  have e₀ := erase_sum Q 0
  have e₁ := erase_sum Q 1
  have e₂ := erase_sum Q 2
  simp only [Routing.first_hit_self] at e₀ e₁
  simp only [h 0 (by decide) 2 (by decide), h 1 (by decide) 2 (by decide),
    Routing.first_hit_self, mul_one] at e₂
  change Q.firstHit 2 0 = u + (p-u)*Q.firstHit 1 0 at hc₀
  change Q.firstHit 2 1 = u*Q.firstHit 0 1 + (p-u) at hc₁
  rw [h₁₀] at hc₀
  rw [h₀₁] at hc₁
  have sol₀ : Q.firstHit 2 0 = u/(1-(p-u)*p) := (eq_div_iff (denom_pos hp hp' hu).ne').mpr
    (by linarith only [hc₀])
  have sol₁ : Q.firstHit 2 1 = (p-u)/(1-u*p) :=
    (eq_div_iff (show 1-u*p ≠ 0 by nlinarith [mul_pos hp (sub_pos.mpr hp'), mul_nonneg (sub_nonneg.mpr hup) hp.le])).mpr
      (by linarith only [hc₁])
  rw [h₁₀, sol₀] at e₀
  rw [h₀₁, sol₁] at e₁
  refine ⟨?_, ?_, by linarith⟩
  · rw [leafValue, mul_div_assoc, add_mul, one_mul]; linarith only [e₀]
  · rw [leafValue, sub_sub_cancel, mul_div_assoc, add_mul, one_mul]; linarith only [e₁]

private theorem leaf_mono {p u v : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : 0 ≤ u) (huv : u ≤ v) :
    leafValue p u ≤ leafValue p v := by
  apply (div_le_div_iff₀ (denom_pos hp hp' hu) (denom_pos hp hp' (hu.trans huv))).mpr
  have hh : 0 ≤ (1+p)*(1-p^2)*(v-u) :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith [mul_pos hp (sub_pos.mpr hp')])) (by linarith)
  linarith only [hh]

/-- The exact graph price on a bidirected three-vertex path. The center splits equally. -/
theorem path_graph_price {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    graphPrice path p = p*(1+p)/(2-p^2) := by
  have hu : 0 ≤ p/2 := by positivity
  have hup : p/2 ≤ p := by linarith
  have formula : leafValue p (p/2) = p*(1+p)/(2-p^2) := by
    unfold leafValue
    have hd := denom_pos hp hp' hu
    exact (div_eq_div_iff hd.ne' (by nlinarith : 2-p^2 ≠ 0)).mpr (by ring)
  rw [← formula]
  apply le_antisymm
  · obtain ⟨A,hG,ha⟩ := (price_iff (G := path) hp hp').mp (le_refl _)
    let u := A.weight 2 0
    have h₀ := A.nonneg 2 0
    have hrow (x) := A.row_le x
    simp only [Fin.sum_univ_three] at hrow
    have hu' : u ≤ p := by linarith [hrow 2, A.nonneg 2 1, A.nonneg 2 2]
    let Q := pathRoute hp hp' h₀ hu'
    obtain ⟨e₀,e₁,_⟩ := path_values hp hp' h₀ hu'
    have hmono (x j : Fin 3) : A.weight x j ≤ Q.weight x j := by
      by_cases had : path x j
      · rcases had.2 with hx|hj
        · subst x
          fin_cases j <;> simp_all [Q, pathRoute, path, u]; linarith [hrow 2,A.nonneg 2 2]
        · subst j
          have hx := had.1
          simpa [Q, pathRoute, hx] using
            (single_le_sum (f := A.weight x) (fun j _ ↦ A.nonneg x j) (mem_univ 2)).trans (A.row_le x)
      · exact (off A hG x j had).le.trans (Q.nonneg x j)
    have hcol (i) : graphPrice path p ≤ Q.exposure i := (ha i).trans
      (sum_le_sum fun x _ ↦ Q.first_hit_mono A hmono x i)
    rcases le_or_gt u (p/2) with h|h
    · exact ((hcol 0).trans_eq e₀).trans (leaf_mono hp hp' h₀ h)
    · exact ((hcol 1).trans_eq e₁).trans (leaf_mono hp hp' (sub_nonneg.mpr hu') (by linarith))
  · apply (price_iff hp hp').mpr
    let Q := pathRoute hp hp' hu hup
    obtain ⟨e₀,e₁,e₂⟩ := path_values hp hp' hu hup
    have hg : Supported Q path := by
      intro x j h
      fin_cases x <;> fin_cases j <;> norm_num [Q, pathRoute, path] at *
    refine ⟨Q,hg,fun i ↦ ?_⟩
    fin_cases i
    · exact e₀.ge
    · change leafValue p (p/2) ≤ Q.exposure 1
      rw [e₁, show p-p/2 = p/2 by ring]
    · change leafValue p (p/2) ≤ Q.exposure 2
      rw [e₂, formula]
      apply (div_le_iff₀ (by nlinarith [mul_pos hp (sub_pos.mpr hp')] : 0 < 2-p^2)).mpr
      nlinarith [mul_pos hp (sub_pos.mpr hp'), mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hp')]

/-- Even a rational budget can give an irrational exact graph price. -/
theorem pair_sink_graph_price {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    graphPrice pairSink p = (3-Real.sqrt (9-8*p))/2 := by
  let t := (3-Real.sqrt (9-8*p))/2
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 9-8*p)
  have hpos := Real.sqrt_nonneg (9-8*p)
  have ht : 0 ≤ t := by dsimp [t]; nlinarith
  have ht₁ : t ≤ 1 := by dsimp [t]; nlinarith
  have heq : t*(1-t) = 2*(p-t) := by dsimp [t]; linarith only [hs]
  have htp : t ≤ p := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hlo := (pair_sink_price_iff hp hp' ht).mpr ⟨htp,heq.le⟩
  have hu := (pair_sink_price_iff hp hp' (ht.trans hlo)).mp le_rfl
  apply le_antisymm _ hlo
  by_contra! hh
  nlinarith only [hu.2, heq, mul_pos (sub_pos.mpr hh)
    (show 0 < 3-graphPrice pairSink p-t by linarith [hu.1])]

private theorem price_embed {G K : Network 3} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (e : Equiv.Perm (Fin 3)) (hg : ∀ x j, G x j → K (e x) (e j)) :
    graphPrice G p ≤ graphPrice K p := by
  obtain ⟨Q,hQ,hr⟩ := (price_iff (G := G) hp hp').mp (le_refl _)
  let R : Routing (Fin 3) p := {
    weight := fun x j ↦ Q.weight (e.symm x) (e.symm j)
    positive := hp
    lt_one := hp'
    nonneg := fun x j ↦ Q.nonneg _ _
    row_le := fun x ↦ (e.symm.sum_comp (Q.weight (e.symm x))).le.trans (Q.row_le _) }
  apply (price_iff hp hp').mpr
  refine ⟨R, fun x j h ↦ by simpa using hg _ _ (hQ _ _ h), fun i ↦ ?_⟩
  have hh : (fun x ↦ Q.firstHit (e.symm x) (e.symm i)) = fun x ↦ R.firstHit x i := by
    apply R.first_hit_unique
    funext x
    by_cases hx : x=i
    · subst x; simp [Routing.hitStep]
    · rw [Q.first_hit_of_ne (fun h ↦ hx (e.symm.injective h))]
      simp only [Routing.hitStep, ite_eq_right hx, R]
      exact e.symm.sum_comp (fun j ↦ Q.weight (e.symm x) j * Q.firstHit j (e.symm i))
  have heq := e.symm.sum_comp (fun x ↦ Q.firstHit x (e.symm i))
  simp only [hh] at heq
  have h₁ := sum_erase_add univ (fun x ↦ R.firstHit x i) (mem_univ i)
  have h₂ := sum_erase_add univ (fun x ↦ Q.firstHit x (e.symm i)) (mem_univ (e.symm i))
  simp only [Routing.first_hit_self] at h₁ h₂
  exact (hr (e.symm i)).trans_eq (by unfold Routing.exposure; linarith only [heq,h₁,h₂])

private def source (x j : Fin 3) : Prop := x≠j ∧ j≠2

private theorem source_le_zero {p : ℝ} (hp : 0 < p) (hp' : p < 1) : graphPrice source p ≤ 0 := by
  obtain ⟨Q,hG,hr⟩ := (price_iff (G := source) hp hp').mp (le_refl _)
  have he := Q.first_hit_unique 2 (fun j ↦ if j=2 then 1 else 0) (by
    funext j
    by_cases hj : j=2
    · simp [Routing.hitStep,hj]
    · simp [Routing.hitStep, hj, mul_ite, off Q hG j 2 (fun h ↦ h.2 rfl)])
  apply (hr 2).trans_eq
  unfold Routing.exposure
  exact sum_eq_zero fun j hj ↦ by simpa [ne_of_mem_erase hj] using (congrFun he j).symm

private abbrev Shape (a : Fin 3 → Fin 3 → Bool) (s : Fin 3) (g : Network 3) :=
  ∀ x j, a x j = true → g (Equiv.swap s 2 x) (Equiv.swap s 2 j)

private theorem shapes (a : Fin 3 → Fin 3 → Bool) (ha : ∀ x, a x x = false) :
    (∀ x, a x (finRotate 3 x) = true) ∨ (∀ x, a x ((finRotate 3).symm x) = true) ∨
      ∃ s, Shape a s path ∨ Shape a s pairSink ∨ Shape a s source := by
  let rows (u v w x y z : Bool) : Fin 3 → Fin 3 → Bool :=
    ![![false,u,v],![w,false,x],![y,z,false]]
  have all : ∀ u v w x y z : Bool, let b := rows u v w x y z
      (∀ j, b j (finRotate 3 j) = true) ∨ (∀ j, b j ((finRotate 3).symm j) = true) ∨
      ∃ s, Shape b s path ∨ Shape b s pairSink ∨ Shape b s source := by
    dsimp only [rows, Shape, path, pairSink, source]
    decide +kernel
  have he : rows (a 0 1) (a 0 2) (a 1 0) (a 1 2) (a 2 0) (a 2 1) = a := by
    funext x j
    fin_cases x <;> fin_cases j <;> first | rfl | exact (ha _).symm
  simpa only [he] using all (a 0 1) (a 0 2) (a 1 0) (a 1 2) (a 2 0) (a 2 1)

/-- At three vertices and every real budget, the maximum non-Hamiltonian graph
price is exactly the larger of the path price and the source-pair price. -/
theorem nonham_graph_max {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    IsGreatest {r : ℝ | ∃ G : Network 3, (¬ ∃ σ, SpanningCycle G σ) ∧ r = graphPrice G p}
      (max (p*(1+p)/(2-p^2)) ((3-Real.sqrt (9-8*p))/2)) := by
  classical
  have hn₁ : ¬∃ σ, SpanningCycle path σ := by
    rintro ⟨σ,ha,_⟩
    have he (x : Fin 3) (h : x≠2) := (ha x).2.resolve_left h
    have bad := σ.injective ((he 0 (by decide)).trans (he 1 (by decide)).symm)
    exact (by decide : (0:Fin 3) ≠ 1) bad
  have hn₂ : ¬∃ σ, SpanningCycle pairSink σ := fun ⟨_,ha,_⟩ ↦ (ha 2).2 rfl
  rw [← path_graph_price hp hp', ← pair_sink_graph_price hp hp']
  constructor
  · rcases le_total (graphPrice path p) (graphPrice pairSink p) with h|h
    · exact ⟨pairSink,hn₂,max_eq_right h⟩
    · exact ⟨path,hn₁,max_eq_left h⟩
  · rintro _ ⟨G,hG,rfl⟩
    let K : Network 3 := fun x j ↦ x≠j ∧ G x j
    have hk : graphPrice G p ≤ graphPrice K p := by
      obtain ⟨Q,hQ,hr⟩ := (price_iff (G := G) hp hp').mp (le_refl _)
      obtain ⟨R,hd,hw,hh⟩ := Q.exists_loopless_same_hits
      exact (price_iff hp hp').mpr ⟨R,fun x j h ↦ ⟨fun he ↦ by
        subst j; simp [hd] at h, hQ _ _ (hw _ _ h)⟩, fun i ↦ by simpa [Routing.exposure,hh] using hr i⟩
    let a (x j : Fin 3) := decide (K x j)
    have hshape := shapes a (fun x ↦ by simp [a,K])
    have no (σ : Equiv.Perm (Fin 3)) (hσ : ∀ x y, ∃ k : Fin 3, σ^[k.val] x = y)
        (ha : ∀ x, a x (σ x) = true) : False :=
      hG ⟨σ,fun x ↦ (of_decide_eq_true (ha x) : K x (σ x)).2,fun x y ↦
        let ⟨k,hk⟩ := hσ x y; ⟨k.val,hk⟩⟩
    rcases hshape with h|h|⟨s,h|h|h⟩
    · exact False.elim (no _ (by decide +kernel : ∀ x y : Fin 3, ∃ k : Fin 3, (finRotate 3)^[k.val] x = y) h)
    · exact False.elim (no _ (by decide +kernel : ∀ x y : Fin 3, ∃ k : Fin 3, (finRotate 3).symm^[k.val] x = y) h)
    · exact hk.trans ((price_embed hp hp' (Equiv.swap s 2) (fun x j h' ↦ h x j (decide_eq_true h'))).trans (le_max_left ..))
    · exact hk.trans ((price_embed hp hp' (Equiv.swap s 2) (fun x j h' ↦ h x j (decide_eq_true h'))).trans (le_max_right ..))
    · have hz := price_embed hp hp' (Equiv.swap s 2) (G := K) (fun x j h' ↦ h x j (decide_eq_true h'))
      apply (hk.trans (hz.trans (source_le_zero hp hp'))).trans
      apply le_trans _ (le_max_left ..)
      rw [path_graph_price hp hp']
      exact div_nonneg (by positivity) (by nlinarith [mul_pos hp (sub_pos.mpr hp')])

end ProgramEquilibrium.TriangleExtremum
