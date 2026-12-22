import Goldberg.Covering.CandidateNormalized
import Goldberg.Covering.CandidateStretch
import Goldberg.Covering.BarrierRealDisk
import Goldberg.Covering.BarrierRealInverse

/-! Normalize the real boundary pair by a disc automorphism. Inversion
then gives the required lens map without having to choose the ordering of
the endpoints. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Metric Function
open scoped ComplexConjugate

variable {U : Set ℂ} {e a : ℂ} {f : ℂ → ℂ}

theorem SymmetricChart.pair (hf : SymmetricChart U e f) (ha : a ∈ frontier U)
    (hm : MapsTo (fun z : ℂ => -conj z) U U) (hn : -conj a ≠ a) :
    ∃ F, PairedChart U e a F := by
  have hc := frontier_subset_closure ha
  have hma : -conj a ∈ closure U := hm.closure (by fun_prop) hc
  have hne : -conj (f a) ≠ f a := by
    rw [← hf.symm a hc]
    exact fun he => hn (hf.closed.injOn hma hc he)
  obtain ⟨t,ht,he⟩ := stretch.move (hf.edge.mapsTo ha) hne
  refine ⟨stretch t ∘ f,⟨?_,?_,?_,?_,?_,?_,?_⟩,he⟩
  · exact (stretch.cont ht).comp hf.cont hf.closed.mapsTo
  · exact (stretch.holo ht).comp hf.holo hf.interior.mapsTo
  · exact (stretch.interior ht).comp hf.interior
  · exact (stretch.closed ht).comp hf.closed
  · exact (stretch.edge ht).comp hf.edge
  · rw [comp_apply,hf.mark,stretch.fixed ht]
  · intro z hz
    rw [comp_apply,comp_apply,hf.symm z hz,stretch.symmetry]

private theorem upperMirror : MapsTo (fun z : ℂ => -conj z) (closure upperDisk)
    (closure upperDisk) := upperDisk_symmetry.closure (by fun_prop)

private theorem upperCompact : IsCompact (closure upperDisk) :=
  upperDisk_jordan.isBounded.isCompact_closure

theorem PairedChart.matching {a : ℝ} {g : ℂ → ℂ}
    (hf : PairedChart lens 0 a f) (hg : PairedChart upperDisk I 1 g) :
    NormalizedLens a (invFunOn g (closure upperDisk) ∘ f) := by
  let k := invFunOn g (closure upperDisk)
  have hk : BijOn k (closedBall 0 1) (closure upperDisk) :=
    bijOn_inverse (Subset.refl _) hg.closed.injOn hg.closed
  have hi : InvOn k g (closure upperDisk) (closedBall 0 1) := hg.closed.invOn_invFunOn
  have ho := upperDisk_jordan.isOpen
  have hone := frontier_subset_closure upperDisk_one_frontier
  have hneg : (-1:ℂ) ∈ closure upperDisk := by simpa using upperMirror hone
  have hsym : g (-1) = -conj (g 1) := by simpa using hg.symm 1 hone
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (continuousOn_inverse upperCompact hg.cont hg.closed).comp hf.cont hf.closed.mapsTo
  · exact (holomorphic_inverse ho subset_closure hg.holo hg.closed.injOn hg.interior).comp
      hf.holo hf.interior.mapsTo
  · exact (bijOn_inverse subset_closure hg.closed.injOn hg.interior).comp hf.interior
  · exact hk.comp hf.closed
  · exact (bijOn_inverse frontier_subset_closure hg.closed.injOn hg.edge).comp hf.edge
  · change k (f 0) = I
    exact (congrArg k (hf.mark.trans hg.mark.symm)).trans
      (hi.1 (frontier_subset_closure upperDisk_I_frontier))
  · intro z hz
    have hm := hf.closed.mapsTo hz
    have hn := hf.closed.mapsTo (lens_symmetry.closure (by fun_prop) hz)
    change k (f (-conj z)) = -conj (k (f z))
    apply hg.closed.injOn (hk.mapsTo hn) (upperMirror (hk.mapsTo hm))
    rw [hi.2 hn,hg.symm _ (hk.mapsTo hm),hi.2 hm,hf.symm z hz]
  · change k (f a) = 1 ∨ k (f a) = -1
    rcases hf.at_pair with hx | hx <;> rcases hg.at_pair with hy | hy
    · exact Or.inl ((congrArg k (hx.trans hy.symm)).trans (hi.1 hone))
    · exact Or.inr ((congrArg k (by simp [hx,hsym,hy] : f a = g (-1))).trans (hi.1 hneg))
    · exact Or.inr ((congrArg k (by simp [hx,hsym,hy] : f a = g (-1))).trans (hi.1 hneg))
    · exact Or.inl ((congrArg k (hx.trans hy.symm)).trans (hi.1 hone))

theorem normalized_of_symmetric {a : ℝ} (ha : (a:ℂ) ∈ frontier lens) (hp : 0 < a)
    (hl : ∃ f, SymmetricChart lens 0 f) (hu : ∃ g, SymmetricChart upperDisk I g) :
    ∃ F, NormalizedLens a F := by
  obtain ⟨f,hf⟩ := hl
  obtain ⟨g,hg⟩ := hu
  have hn : -conj (a:ℂ) ≠ a := by
    intro he
    have he' := congrArg Complex.re he
    simp at he'
    linarith
  obtain ⟨F,hF⟩ := hf.pair ha lens_symmetry hn
  obtain ⟨G,hG⟩ := hg.pair upperDisk_one_frontier upperDisk_symmetry (by norm_num)
  exact ⟨_,hF.matching hG⟩

end Goldberg.Barrier
