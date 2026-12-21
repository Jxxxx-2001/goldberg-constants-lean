import Goldberg.LocusLimit
import Goldberg.CompactFamily
import Goldberg.Main

/-! The compactness hypothesis of the first-round theorem is discharged here. -/
noncomputable section
namespace Goldberg

theorem locus_closed : IsClosed locus :=
  locus_closed_of_bounded admissible_band_bound

theorem compact_marked_locus : IsCompact locus := locus_compact locus_closed

theorem exists_minimizer {μ : ℝ} {h : ℂ → ℂ} (hc : Canonical μ h) (hu : μ < 0.0253) :
    ∃ f a b s, Triple f a b s ∧ radius f ≤ 0.0255 ∧ Minimizes f a b :=
  minimum_exists hc hu locus_closed

theorem goldberg_of_six_inputs
    (candidate : ∃ μ h, Canonical μ h ∧ μ < 0.0253)
    (peripheral : PeripheralTrace) (outer : OuterGeometry)
    (three : BoundsThree) (split : BoundsSplit) (seam : SeamConstruction) :
    GoldbergConjecture :=
  goldberg_of_geometric_inputs candidate peripheral outer three split seam locus_closed

end Goldberg

#print axioms Goldberg.locus_closed
#print axioms Goldberg.goldberg_of_six_inputs
