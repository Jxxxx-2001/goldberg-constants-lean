import Goldberg.Definitions.Double
import Goldberg.Monodromy.TwoPointDeck

/-! Independence of the normalized candidate from the choice of a chart.
These results assume only the geometric definition of a candidate. -/
noncomputable section
open Set Function UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio

namespace Goldberg

variable {μ ν : ℝ} {h g : ℂ → ℂ}

namespace TwoPoint

/-- The image subgroup at the projection of a chosen lift is precisely the
subgroup with the specified deck labels. -/
theorem range_candidate_iff (hc : Canonical μ h) {q : ℍ → punctures μ}
    (hq : IsQuotientCoveringMap q H₂) (he : ∀ z : ℍ, h (q z) = lambdaRatio z)
    {x : Omega} (e : lambdaPunctured ⁻¹' {x})
    (b : candidateMap hc ⁻¹' {x}) (hb : q e = b) (γ : FundamentalGroup Omega x) :
    γ ∈ (FundamentalGroup.mapOfEq (candidateMap hc) b.2).range ↔ liftLabel e γ ∈ H₂ := by
  let Q : C(ℍ, punctures μ) := ⟨q,hq.continuous⟩
  let p := candidateMap hc
  have hp : IsCoveringMap p := hc.cover
  have hcomp : p ∘ Q = lambdaPunctured := by
    funext z
    exact Subtype.ext (he z)
  rw [← fixes_sheet_iff_mem_range p hp b γ]
  change hp.monodromy γ.asHom b = b ↔ _
  rw [← Subtype.val_inj,monodromy_projects lambdaPunctured_quotientCovering.isCoveringMap
    hp Q hcomp e b hb, ← lambdaPunctured_quotientCovering.unop_fundamentalGroupToMulOpposite_smul]
  change q (liftLabel e γ • e.val) = b.val ↔ _
  rw [← hb, hq.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨d,hd⟩
    have hde : (d : Deck) = liftLabel e γ := IsCancelSMul.right_cancel _ _ e.val hd
    exact hde ▸ d.property
  · exact fun hd => ⟨⟨liftLabel e γ,hd⟩,rfl⟩

theorem candidate_inclusion (hc : Canonical μ h) (hd : Canonical ν g) :
    pointedRangeInclusion (candidateMap hd) (candidateMap hc) := by
  obtain ⟨q,hq,he⟩ := hd.uniformization
  obtain ⟨z⟩ := (inferInstance : Nonempty ℍ)
  let F := candidateMap hd
  let e : lambdaPunctured ⁻¹' {F (q z)} := ⟨z,Subtype.ext (he z).symm⟩
  let b : F ⁻¹' {F (q z)} := ⟨q z,rfl⟩
  refine inclusion_of_deck F hc (q z) e ?_
  intro γ hγ
  apply (range_candidate_iff hd hq he e b rfl γ).mp
  obtain ⟨δ,rfl⟩ := hγ
  refine ⟨δ,?_⟩
  change FundamentalGroup.mapOfEq F (x := q z) rfl δ = FundamentalGroup.map F (q z) δ
  rw [FundamentalGroup.mapOfEq_apply]
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

end TwoPoint

theorem Canonical.unique_one (hc : Canonical μ h) :
    ∀ z ∈ disk, h z = 1 → z = (μ:ℂ) := by
  intro z hz he
  simpa using ((Data.mem_one hc.data).mpr ⟨hz,he⟩)

theorem Canonical.comparison (hc : Canonical μ h) (hd : Canonical ν g) :
    μ ≤ ν ∧ (ν = μ → Rotated g h) := by
  have h0 : ∀ z ∈ disk, h z = 0 → z = -(μ:ℂ) := by
    intro z hz he
    simpa using ((Data.mem_zero hc.data).mpr ⟨hz,he⟩)
  rw [← hd.radius_eq,hd.data.radius_eq,max_self]
  exact TwoPoint.radius_rigidity_of_range hc.pos hc.lt_one hd.data.at_a.1 hd.data.at_s.1
    (Data.holo hd.data) (Data.holo hc.data) hd.data.at_a.2 hd.data.at_s.2 h0 hc.unique_one
    hc.data.at_a.2 hc.data.at_s.2 hd.data.omits hc.data.omits hc.cover
    (TwoPoint.candidate_inclusion hc hd)

/-- The two real marked positions remove the final rotation ambiguity. -/
theorem Canonical.unique (hc : Canonical μ h) (hd : Canonical ν g) :
    μ = ν ∧ EqOn h g disk := by
  have he := le_antisymm (hc.comparison hd).1 (hd.comparison hc).1
  subst ν
  obtain ⟨u,hu,hu'⟩ := (hc.comparison hd).2 rfl
  have hmu := hd.data.at_s.1
  have hmem : u * (μ:ℂ) ∈ disk := mem_disk.mpr (by
    rw [norm_mul,hu,one_mul]
    exact mem_disk.mp hmu)
  have hval : h (u * (μ:ℂ)) = 1 := (hu' hmu).symm.trans hd.data.at_s.2
  have hunit : u = 1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hc.pos.ne')
    ((hc.unique_one _ hmem hval).trans (one_mul _).symm)
  subst u
  exact ⟨rfl,fun z hz => by simpa only [one_mul] using (hu' hz).symm⟩

theorem Canonical.candidate_set (hc : Canonical μ h) : candidateRadii = {μ} := by
  ext ν
  constructor
  · rintro ⟨g,hg⟩
    exact (hg.unique hc).1
  · rintro rfl
    exact ⟨h,hc⟩

theorem Canonical.intrinsic (hc : Canonical μ h) : μ₂ = μ := by
  rw [μ₂,hc.candidate_set,csInf_singleton]

end Goldberg
