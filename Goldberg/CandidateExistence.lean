import Goldberg.CandidateLens
import Goldberg.CandidateFillMarked
import Goldberg.CandidateRight
import Goldberg.CandidateUnique

/-! Unconditional existence, uniqueness on the disc, and the numerical
upper estimate for the two-point candidate. No minimizing property is
used in constructing this coordinate or proving its uniqueness. -/
noncomputable section
namespace Goldberg

theorem candidate_exists : ∃ μ h, Canonical μ h ∧ μ < 0.0253 := by
  obtain ⟨g,hg⟩ := Barrier.exists_normalized_lens
  obtain ⟨μ,hp,h1,hq⟩ := hg.right
  exact ⟨μ,hq.candidate hp h1⟩

theorem canonical_μ₂ : ∃ h, Canonical μ₂ h := by
  obtain ⟨μ,h,hc,_⟩ := candidate_exists
  exact ⟨h,by rwa [hc.intrinsic]⟩

theorem μ₂_lt_cutoff : μ₂ < 0.0253 := by
  obtain ⟨μ,h,hc,hu⟩ := candidate_exists
  rwa [hc.intrinsic]

theorem μ₂_pos : 0 < μ₂ := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  exact hc.pos

theorem candidateRadii_eq : candidateRadii = {μ₂} := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  exact hc.candidate_set

theorem A₂_lt_cutoff : A₂ < 0.0253 := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  exact lt_of_le_of_lt hc.upper μ₂_lt_cutoff

end Goldberg

#print axioms Goldberg.candidate_exists
#print axioms Goldberg.canonical_μ₂
#print axioms Goldberg.μ₂_lt_cutoff
#print axioms Goldberg.A₂_lt_cutoff
