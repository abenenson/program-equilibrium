module

public import ProgramEquilibrium.FourIntervals
public import ProgramEquilibrium.FourRelabel

/-! # An upper price for every labelled four-player graph without a spanning cycle -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus

private structure Cover where
  mask : ℕ
  representative : ℕ
  relabel : Fin 4 → Fin 4

/-- The relabelling sends each labelled maximal graph to one of the seven priced graphs. -/
private def covers : List Cover := [
  ⟨0x1ff,0x1ff,![2,1,0,3]⟩,
  ⟨0x27f,0x27f,![0,1,3,2]⟩,
  ⟨0x2df,0x2df,![0,2,1,3]⟩,
  ⟨0x2fd,0x2fd,![0,1,2,3]⟩,
  ⟨0x36f,0x36f,![0,2,1,3]⟩,
  ⟨0x3cf,0x27f,![0,3,1,2]⟩,
  ⟨0x3de,0x2fd,![0,2,1,3]⟩,
  ⟨0x3fc,0x3fc,![3,2,1,0]⟩,
  ⟨0x4bf,0x27f,![1,0,3,2]⟩,
  ⟨0x4ef,0x2fd,![1,0,2,3]⟩,
  ⟨0x4fb,0x2df,![2,0,1,3]⟩,
  ⟨0x5bd,0x36f,![2,0,1,3]⟩,
  ⟨0x5e7,0x3fc,![2,3,1,0]⟩,
  ⟨0x5f3,0x2fd,![2,0,1,3]⟩,
  ⟨0x5f9,0x27f,![3,0,1,2]⟩,
  ⟨0x66f,0x2df,![0,2,3,1]⟩,
  ⟨0x67b,0x2fd,![0,1,3,2]⟩,
  ⟨0x69f,0x2fd,![1,0,3,2]⟩,
  ⟨0x6bd,0x2df,![2,0,3,1]⟩,
  ⟨0x6cf,0x36f,![0,3,2,1]⟩,
  ⟨0x6f9,0x36f,![3,0,2,1]⟩,
  ⟨0x767,0x2fd,![1,3,2,0]⟩,
  ⟨0x7bc,0x2fd,![3,1,2,0]⟩,
  ⟨0x7ed,0x7ed,![3,1,2,0]⟩,
  ⟨0x93f,0x3fc,![2,1,3,0]⟩,
  ⟨0x95f,0x2fd,![1,2,0,3]⟩,
  ⟨0x9bb,0x2fd,![2,1,0,3]⟩,
  ⟨0x9d7,0x27f,![1,3,0,2]⟩,
  ⟨0x9db,0x2df,![2,1,0,3]⟩,
  ⟨0x9f6,0x36f,![2,1,0,3]⟩,
  ⟨0x9fa,0x27f,![3,1,0,2]⟩,
  ⟨0xa5f,0x36f,![0,2,3,1]⟩,
  ⟨0xad7,0x2fd,![1,3,0,2]⟩,
  ⟨0xb2f,0x2fd,![1,2,3,0]⟩,
  ⟨0xb4f,0x2df,![0,3,2,1]⟩,
  ⟨0xb7e,0x7ed,![3,2,1,0]⟩,
  ⟨0xbcb,0x2fd,![0,3,1,2]⟩,
  ⟨0xbd6,0x2df,![2,3,0,1]⟩,
  ⟨0xbda,0x36f,![3,2,0,1]⟩,
  ⟨0xbf4,0x2fd,![3,2,1,0]⟩,
  ⟨0xcbb,0x36f,![2,0,3,1]⟩,
  ⟨0xcfa,0x2fd,![3,1,0,2]⟩,
  ⟨0xd3d,0x2fd,![2,1,3,0]⟩,
  ⟨0xdb7,0x7ed,![2,3,1,0]⟩,
  ⟨0xdb9,0x2df,![3,0,2,1]⟩,
  ⟨0xdd3,0x36f,![2,3,0,1]⟩,
  ⟨0xdd9,0x2fd,![3,0,1,2]⟩,
  ⟨0xde6,0x2fd,![2,3,1,0]⟩,
  ⟨0xdf2,0x2df,![3,2,0,1]⟩,
  ⟨0xe3f,0x1ff,![2,1,3,0]⟩,
  ⟨0xe4f,0x27f,![0,3,2,1]⟩,
  ⟨0xe6e,0x2fd,![0,2,3,1]⟩,
  ⟨0xe7a,0x3fc,![3,2,0,1]⟩,
  ⟨0xe97,0x3fc,![2,3,0,1]⟩,
  ⟨0xeb5,0x2fd,![2,0,3,1]⟩,
  ⟨0xeb9,0x27f,![3,0,2,1]⟩,
  ⟨0xedb,0x7ed,![3,1,0,2]⟩,
  ⟨0xf27,0x27f,![1,3,2,0]⟩,
  ⟨0xf2d,0x2df,![2,1,3,0]⟩,
  ⟨0xf36,0x36f,![2,1,3,0]⟩,
  ⟨0xf3c,0x27f,![3,1,2,0]⟩,
  ⟨0xf4d,0x2fd,![0,3,2,1]⟩,
  ⟨0xf66,0x2df,![2,3,1,0]⟩,
  ⟨0xf6c,0x36f,![3,2,1,0]⟩,
  ⟨0xf72,0x2fd,![3,2,0,1]⟩,
  ⟨0xf96,0x2fd,![2,3,0,1]⟩,
  ⟨0xfa5,0x36f,![2,3,1,0]⟩,
  ⟨0xfa9,0x2fd,![3,0,2,1]⟩,
  ⟨0xfb4,0x2df,![3,2,1,0]⟩,
  ⟨0xfc7,0x1ff,![2,3,1,0]⟩,
  ⟨0xfc9,0x3fc,![3,0,2,1]⟩,
  ⟨0xfd2,0x27f,![3,2,0,1]⟩,
  ⟨0xfe4,0x27f,![3,2,1,0]⟩,
  ⟨0xff8,0x1ff,![3,2,1,0]⟩]

private def isValid (t : Cover) : Bool :=
  decide (t.representative ∈ cases.map Case.mask) &&
  decide (∀ x y, t.relabel x = t.relabel y → x = y) &&
  decide (∀ x j, edge t.mask x j = edge t.representative (t.relabel x) (t.relabel j))

private theorem covers_valid : covers.all isValid := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem covers_all : (List.range 4096).all (fun g ↦ hasCycle g ||
    covers.any (fun t ↦ g &&& t.mask == g)) := by decide +kernel

private theorem network_mono {g m : ℕ} (h : g &&& m = g) (x j : Fin 4) :
    network g x j → network m x j := by
  intro he
  simp only [network,edge,Bool.and_eq_true] at he ⊢
  refine ⟨he.1,?_⟩
  have hh := congrArg (fun a : ℕ ↦ a.testBit (3*x.val + (if j < x then j.val else j.val-1))) h
  simp only [Nat.testBit_and,he.2,Bool.true_and] at hh
  exact hh

/-- At budget one half every non-Hamiltonian loopless digraph on four vertices has
optimal additive price at most 0.58661. The conclusion ranges over real routings. -/
theorem all_nonham_price_le (g : Fin 4096) (h : ¬ ∃ σ, SpanningCycle (network g) σ) :
    price g ≤ (58661/100000 : ℝ) := by
  have hg : hasCycle g = false := Bool.eq_false_iff.mpr (fun hh ↦ h ((has_cycle_iff _).mp hh))
  have hh := List.all_eq_true.mp covers_all g.val (List.mem_range.mpr g.isLt)
  simp only [hg,Bool.false_or,List.any_eq_true,beq_iff_eq] at hh
  obtain ⟨t,ht,hsub⟩ := hh
  have hv := List.all_eq_true.mp covers_valid _ ht
  simp only [isValid,Bool.and_eq_true,decide_eq_true_eq,List.mem_map] at hv
  obtain ⟨⟨⟨z,hz,he⟩,hinj⟩,hnet⟩ := hv
  let e := Equiv.ofBijective t.relabel (Finite.injective_iff_bijective.mp hinj)
  have hbound := price_le_of_embedding (g := g.val) (m := t.representative) e (by
    intro x j hx
    exact (hnet x j).symm.trans (network_mono hsub x j hx))
  have endpoints : ∀ z ∈ cases, z.upper ≤ 58661/100000 := by decide +kernel
  rw [← he] at hbound
  refine hbound.trans ((price_intervals z hz).2.trans ?_)
  calc (z.upper : ℝ) ≤ ((58661/100000 : ℚ) : ℝ) := Rat.cast_le.mpr (endpoints z hz)
       _ = _ := by norm_num

/-- Every fully cooperating adaptive additive equilibrium on one of the non-Hamiltonian
four-player graphs satisfies the certified ceiling at expected budget one half. -/
theorem adaptive_cost_le (g : Fin 4096) (hg : ¬ ∃ σ, SpanningCycle (network g) σ)
    (P : Profile (network g)) {b c : ℝ} (hb : 0 < b)
    (h : ExpectedBudget (openProfile P) (1/2)) (hc : Cooperates (openProfile P))
    (hn : Nash (openProfile P) b c) : c/b ≤ 58661/100000 := by
  have hp := adaptive_price_bound P (by norm_num) (by norm_num) h hc hn hb
  exact hp.1.trans (hp.2.trans (all_nonham_price_le g hg))

end ProgramEquilibrium.FourCensus
