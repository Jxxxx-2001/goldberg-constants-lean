import Goldberg.Covering.CandidatePaired
import Goldberg.Covering.CandidateFillMark
import Goldberg.Covering.BarrierRealNormalize

/-! Existence of the three-point normalized conformal map from the lens
to the upper half-disc, including the boundary homeomorphism. -/
namespace Goldberg.Barrier

theorem exists_normalized_lens : ∃ g, NormalizedLens lensMark g :=
  normalized_of_symmetric (lens_base (by rw [abs_of_pos lensMark_pos]))
    lensMark_pos exists_lens_chart exists_upperDisk_chart

end Goldberg.Barrier
