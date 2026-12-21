import Goldberg.RoundTwo
import Goldberg.OuterLiftCells
import Goldberg.SurgeryAlgebra

/-! Neither construction involves a competitor. The first
depends only on a pair of distinct points in a round disk. The second
depends only on the center and two radii of a circular annulus. -/
noncomputable section
namespace Goldberg

theorem conclusion_of_cut_and_algebra (cut : Outer.ChordCut) (alg : Surgery.LaurentAlgebra) :
    ∃ h, Conclusion μ₂ h := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  refine ⟨h,reduction hc μ₂_lt_cutoff ?_ Outer.outer_trace derivative_bounds.2
    derivative_bounds.1 (SeamConstruction.surgery (Surgery.LaurentAlgebra.seam alg)) locus_closed⟩
  exact inclusion_of_peripheralTrace hc (Outer.peripheral_of_cut cut)

theorem goldberg_of_cut_and_algebra (cut : Outer.ChordCut) (alg : Surgery.LaurentAlgebra) :
    GoldbergConjecture := by
  obtain ⟨h,hc⟩ := conclusion_of_cut_and_algebra cut alg
  exact ⟨μ₂,h,hc⟩

theorem value_of_cut_and_algebra (cut : Outer.ChordCut) (alg : Surgery.LaurentAlgebra) :
    A₂ = μ₂ := by
  obtain ⟨_,hc⟩ := conclusion_of_cut_and_algebra cut alg
  exact hc.value

theorem coalescence_of_algebra (alg : Surgery.LaurentAlgebra)
    {f : ℂ → ℂ} {a b s : ℂ} (ht : Triple f a b s) (hr : radius f ≤ 0.0255)
    (hm : Minimizes f a b) : a = b :=
  coalesce derivative_bounds.1 (SeamConstruction.surgery (Surgery.LaurentAlgebra.seam alg)) ht hr hm

theorem double_of_cut (cut : Outer.ChordCut) {h f : ℂ → ℂ} (hc : Canonical μ₂ h)
    {a s : ℂ} (hf : Triple f a a s) (hr : radius f ≤ 0.0255) :
    μ₂ ≤ radius f ∧ (radius f = μ₂ → Rotated f h) :=
  double_rigidity hc (inclusion_of_peripheralTrace hc (Outer.peripheral_of_cut cut)) hf hr

end Goldberg
#print axioms Goldberg.goldberg_of_cut_and_algebra
#print axioms Goldberg.value_of_cut_and_algebra
