module

public import ProgramEquilibrium.FourCensus
public import ProgramEquilibrium.AdaptivePrice
public import Mathlib.Data.Rat.BigOperators

/-! # Rational routing and first-hit witnesses for the four-player prices -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset

structure Case where
  mask : ℕ
  lower : ℚ
  upper : ℚ
  weights : Fin 4 → Fin 4 → ℚ
  hits : Fin 4 → Fin 4 → ℚ

def cases : List Case := [
  ⟨0x1ff, 20661/38137, 1693/3125,
    ![![0, 0, 24363/62500, 6887/62500], ![24363/62500, 0, 0, 6887/62500], ![0, 24363/62500, 0, 6887/62500], ![0, 0, 0, 0]],
    ![![1, 593555769/3906250000, 24363/62500, 6887/38137], ![24363/62500, 1, 593555769/3906250000, 6887/38137], ![593555769/3906250000, 24363/62500, 1, 6887/38137], ![0, 0, 0, 1]]⟩,
  ⟨0x27f, 25604/43901, 58323/100000,
    ![![0, 6401/25000, 116923/1000000, 127037/1000000], ![0, 0, 256211/1000000, 243789/1000000], ![1/2, 0, 0, 0], ![1/2, 0, 0, 0]],
    ![![1, 12802/43901, 9126163222/45263581611, 9472836778/45436918389], ![1/4, 1, 222972923/794097923, 12290543389/45436918389], ![1/2, 6401/43901, 1, 4736418389/45436918389], ![1/2, 6401/43901, 4563081611/45263581611, 1]]⟩,
  ⟨0x2df, 7565446583/13715400000, 55161/100000,
    ![![0, 0, 18231/125000, 44269/125000], ![52079/200000, 0, 47921/200000, 0], ![69619/1000000, 430381/1000000, 0, 0], ![1/2, 0, 0, 0]],
    ![![1, 2615425337/33865425337, 12154/68577, 2646927799636877/7253164335399377], ![55415212099/179375712099, 1, 3919246583/13715400000, 2453176024410631/21759493006198131], ![36337612099/179375712099, 29514237837/67730850674, 1, 1608629750010631/21759493006198131], ![1/2, 2615425337/67730850674, 6077/68577, 1]]⟩,
  ⟨0x2fd, 83946682787/143107000000, 58661/100000,
    ![![0, 54321/250000, 0, 70679/250000], ![0, 0, 420949/1000000, 79051/1000000], ![392241/1000000, 107759/1000000, 0, 0], ![1/2, 0, 0, 0]],
    ![![1, 36214/143107, 15244247086/141675623543, 71767056192235411/229690611095360411], ![204638956709/954638956709, 1, 60240748543/141675623543, 31432804006735411/229690611095360411], ![793000456709/1909277913418, 29625682787/143107000000, 1, 31537149414860411/229690611095360411], ![1/2, 18107/143107, 7622123543/141675623543, 1]]⟩,
  ⟨0x36f, 3821281/7178719, 53231/100000,
    ![![0, 1/4, 1/4, 0], ![321281/1000000, 0, 0, 178719/1000000], ![321281/1000000, 0, 0, 178719/1000000], ![1/2, 0, 0, 0]],
    ![![1, 2000000/7178719, 2000000/7178719, 59573/559573], ![821281/2000000, 1, 821281/7178719, 119146/559573], ![821281/2000000, 821281/7178719, 1, 119146/559573], ![1/2, 1000000/7178719, 1000000/7178719, 1]]⟩,
  ⟨0x3fc, 1/2, 1/2,
    ![![0, 0, 0, 1/2], ![0, 0, 1/2, 0], ![0, 1/2, 0, 0], ![1/2, 0, 0, 0]],
    ![![1, 0, 0, 1/2], ![0, 1, 1/2, 0], ![0, 1/2, 1, 0], ![1/2, 0, 0, 1]]⟩,
  ⟨0x7ed, 0, 0,
    ![![0, 1/4, 0, 1/4], ![1/4, 0, 0, 1/4], ![0, 1/4, 0, 1/4], ![1/4, 1/4, 0, 0]],
    ![![1, 1/3, 0, 1/3], ![1/3, 1, 0, 1/3], ![1/6, 1/3, 1, 1/3], ![1/3, 1/3, 0, 1]]⟩]


/-- Best additive ratio on a mask at budget one half. -/
noncomputable def price (g : ℕ) := graphPrice (network g) (1/2)

private def Valid (z : Case) := (∀ x j, 0 ≤ z.weights x j) ∧
  (∀ x, ∑ j, z.weights x j ≤ 1/2) ∧ (∀ x j, 0 < z.weights x j → edge z.mask x j) ∧
  (∀ x i, z.hits x i = if x = i then 1 else ∑ j, z.weights x j * z.hits j i) ∧
  (∀ i, z.lower ≤ ∑ x ∈ univ.erase i, z.hits x i)

private theorem lower_of_valid (z : Case) (h : Valid z) : (z.lower : ℝ) ≤ price z.mask := by
  let Q : Routing (Fin 4) (1/2 : ℝ) := {
    weight := fun x j ↦ z.weights x j
    nonneg := fun x j ↦ by exact_mod_cast h.1 x j
    row_le := fun x ↦ by
      have hh : (↑(∑ j, z.weights x j) : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast h.2.1 x
      simpa using hh
    positive := by norm_num
    lt_one := by norm_num }
  have hed (x j) (hp : 0 < Q.weight x j) : network z.mask x j :=
    h.2.2.1 x j (by change 0 < (z.weights x j : ℝ) at hp; exact_mod_cast hp)
  have hh (i) := Q.first_hit_unique i (fun x ↦ (z.hits x i : ℝ)) (by
    funext x
    simp only [Routing.hitStep,Q]
    split_ifs with he
    · exact_mod_cast (by simpa [he] using (h.2.2.2.1 x i).symm : 1 = z.hits x i)
    · exact_mod_cast (by simpa [he] using (h.2.2.2.1 x i).symm : ∑ j, _ * _ = z.hits x i))
  obtain ⟨_,_,_,hm⟩ := Routing.graph_value_attained (network z.mask) (p := (1/2:ℝ))
    (by norm_num) (by norm_num) _ Routing.continuous_least_exposure
  apply le_trans _ (hm Q hed)
  apply le_inf'
  intro i _
  simp only [← hh]
  exact_mod_cast h.2.2.2.2 i

/-- All seven tabulated lower prices are attained or exceeded by a certified feasible routing. -/
theorem price_lowers : ∀ z ∈ cases, (z.lower : ℝ) ≤ price z.mask := by
  have h : ∀ z ∈ cases, Valid z := by unfold Valid; decide +kernel
  exact fun z hz ↦ lower_of_valid z (h z hz)

private theorem price_le_of_source (g : ℕ) (s : Finset (Fin 4)) (hs : s.Nonempty)
    (h : ∀ x ∉ s, ∀ y ∈ s, edge g x y = false) : price g ≤ threshold s.card (1/2) := by
  obtain ⟨Q,hG,he,_⟩ := Routing.graph_value_attained (network g) (p := (1/2:ℝ))
    (by norm_num) (by norm_num) _ Routing.continuous_least_exposure
  rw [price,graphPrice,he]
  apply Q.price_le_of_cut s hs _ (fun i ↦ inf'_le _ (mem_univ i))
  intro x hx y hy
  apply le_antisymm _ (Q.nonneg x y)
  apply le_of_not_gt
  exact fun hh ↦ Bool.noConfusion ((h x hx y hy).symm.trans (hG x y hh))

/-- The source pair in 3fc and the isolated target in 7ed certify the two exact upper endpoints. -/
theorem cut_price_uppers : price 0x3fc ≤ 1/2 ∧ price 0x7ed ≤ 0 := by
  constructor
  · have h := price_le_of_source 0x3fc {1,2} (by decide) (by decide +kernel)
    simpa [threshold] using h
  · have h := price_le_of_source 0x7ed {2} (by decide) (by decide +kernel)
    simpa [threshold] using h

end ProgramEquilibrium.FourCensus
