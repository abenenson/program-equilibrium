module

public import ProgramEquilibrium.PriceReplay

/-! # Array replay of scaled integer residuals at the corners of a cell -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset

structure Residuals where
  v₀ : ℤ
  v₁ : ℤ
  v₂ : ℤ
  v₃ : ℤ
  deriving Inhabited

def Residuals.get (v : Residuals) : V → ℤ := ![v.v₀,v.v₁,v.v₂,v.v₃]

def plus (v w : Residuals) : Residuals :=
  ⟨v.v₀+w.v₀, v.v₁+w.v₁, v.v₂+w.v₂, v.v₃+w.v₃⟩

private theorem get_plus (v w : Residuals) (i : V) :
    (plus v w).get i = v.get i + w.get i := by fin_cases i <;> rfl

def stride (cs : Choices) (k : V) : ℕ := ![(cs 1).length*(cs 2).length*(cs 3).length,
  (cs 2).length*(cs 3).length, (cs 3).length, 1] k

/-- A finite check ties the array's mixed-radix indexing to the product of the four menus. -/
def validLayout (cs : Choices) (size : ℕ) := allCorners cs fun f ↦
  let idx := cornerIndex cs f
  decide (idx < size) && decide (∀ k : V, ∀ a ∈ cs k,
    (idx / stride cs k % (cs k).length = (cs k).idxOf a ↔ f k = a) ∧
    idx - (cs k).idxOf (f k)*stride cs k + (cs k).idxOf a*stride cs k =
      cornerIndex cs (Function.update f k a))

def half (cs : Choices) (data : Array Residuals) (k a b : V) :=
  let s := stride cs k
  let u := (cs k).idxOf a
  let v := (cs k).idxOf b
  data.mapIdx fun idx row ↦ if idx/s%(cs k).length = u then
    plus row data[idx-u*s+v*s]! else plus row row

def table (cs : Choices) (data : Array Residuals) : Table := fun f ↦ data[cornerIndex cs f]!.get

private theorem half_spec {cs : Choices} {data : Array Residuals} (hl : validLayout cs data.size)
    {k a b : V} (ha : a ∈ cs k) (hb : b ∈ cs k) {t : Table}
    (ht : ∀ f ∈ Fintype.piFinset (options cs), ∀ i, t f i = table cs data f i) :
    ∀ f ∈ Fintype.piFinset (options cs), ∀ i,
      child t k a b f i = table cs (half cs data k a b) f i := by
  intro f hf i
  have h := all_corners_spec hl hf
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hu : Function.update f k b ∈ Fintype.piFinset (options cs) := by
    apply Fintype.mem_piFinset.mpr
    intro x
    by_cases he : x = k
    · subst x; simpa [options] using hb
    · simpa [Function.update_of_ne he] using Fintype.mem_piFinset.mp hf x
  have he := (h.2 k a ha).1
  have hi := (h.2 k b hb).2
  dsimp only [table]
  rw [getElem!_pos (half cs data k a b) _ (by simpa only [half,Array.size_mapIdx] using h.1)]
  simp only [half,Array.getElem_mapIdx]
  by_cases eq : f k = a
  · rw [eq] at hi
    simp only [ite_eq_left (he.mpr eq), get_plus, child, ite_eq_left eq, hi,ht f hf i,ht _ hu i,
      table,getElem!_pos data (cornerIndex cs f) h.1]
  · simp [ite_eq_right (fun e ↦ eq (he.mp e)), get_plus, child,eq, ht f hf i,table,
      getElem!_pos data (cornerIndex cs f) h.1,two_mul]

def separates (w : V → ℕ) (v : Residuals) := decide
  ((w 0 : ℤ)*v.v₀ + (w 1 : ℤ)*v.v₁ + (w 2 : ℤ)*v.v₂ + (w 3 : ℤ)*v.v₃ ≤ 0)

def Cert.cached (cs : Choices) (data : Array Residuals) : Cert → Bool
  | .leaf w => decide (0 < w 0 + w 1 + w 2 + w 3) && data.all (separates w)
  | .split k a b l h => (a ∈ cs k && b ∈ cs k && a != b) &&
      l.cached cs (half cs data k a b) && h.cached cs (half cs data k b a)

theorem Cert.replay_of_cached (cert : Cert) {cs : Choices} {data : Array Residuals} {t : Table}
    (hl : validLayout cs data.size)
    (ht : ∀ f ∈ Fintype.piFinset (options cs), ∀ i, t f i = table cs data f i)
    (hc : cert.cached cs data) : cert.replay cs t := by
  induction cert generalizing data t with
  | leaf w =>
    simp only [Cert.cached,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true] at hc
    simp only [Cert.replay,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by simpa [Fin.sum_univ_four,add_assoc] using hc.1,?_⟩
    simp only [allCorners,List.all_eq_true]
    intro a ha b hb c hcc d hd
    let f : V → V := ![a,b,c,d]
    have hf : f ∈ Fintype.piFinset (options cs) := by
      apply Fintype.mem_piFinset.mpr
      intro x; fin_cases x <;> simpa [f,options] using! (by first | exact ha | exact hb | exact hcc | exact hd)
    have h := all_corners_spec hl hf
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hx := of_decide_eq_true (hc.2 _ h.1)
    change decide (∑ i, (w i : ℤ)*t f i ≤ 0) = true
    simp only [decide_eq_true_eq, ht f hf,table,getElem!_pos data (cornerIndex cs f) h.1,Fin.sum_univ_four]
    simpa [Residuals.get,add_assoc] using hx
  | split k a b l r ihl ihr =>
    simp only [Cert.cached,Cert.replay,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hc ⊢
    obtain ⟨⟨hh,h1⟩,h2⟩ := hc
    exact ⟨⟨hh,ihl (by simpa [half] using hl) (half_spec hl hh.1.1 hh.1.2 ht) h1⟩,
      ihr (by simpa [half] using hl) (half_spec hl hh.1.2 hh.1.1 ht) h2⟩

end ProgramEquilibrium.FourCensus
