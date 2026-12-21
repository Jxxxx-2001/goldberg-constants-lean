import Goldberg.Basic
import ModularLambdaCuspLabels
import ModularLambdaCuspCover
import TauCeti.Topology.Covering.Quotient

/-! Intermediate coverings. The subgroup of the candidate is defined by the
actual positive deck transformations of the Belgian Chocolate library. -/
noncomputable section
namespace Goldberg
open Set Topology UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio

abbrev Omega := ↥({0,1}ᶜ : Set ℂ)
abbrev Deck := gammaTwoProjective
def H₂ : Subgroup Deck := Subgroup.closure {zeroCuspDeck ^ 2, oneCuspDeck}

theorem double_zero_mem : zeroCuspDeck ^ 2 ∈ H₂ :=
  Subgroup.subset_closure (by simp)
theorem single_one_mem : oneCuspDeck ∈ H₂ :=
  Subgroup.subset_closure (by simp)

/-- Construct the unfilled topological covering for an arbitrary subgroup. -/
abbrev Surface (H : Subgroup Deck) := Quotient (MulAction.orbitRel H ℍ)
def quotientChart (H : Subgroup Deck) : ℍ → Surface H :=
  Quotient.mk (MulAction.orbitRel H ℍ)

theorem chartCover (H : Subgroup Deck) :
    IsQuotientCoveringMap (quotientChart H) H where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g :=
    lambdaPunctured_quotientCovering.continuous_const_smul g.val
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint z := by
    obtain ⟨U,hU,h⟩ := lambdaPunctured_quotientCovering.disjoint z
    exact ⟨U,hU,fun g hg => Subtype.ext (h g.val hg)⟩

def surfaceMap (H : Subgroup Deck) : Surface H → Omega :=
  Quotient.lift lambdaPunctured (by
    intro x y hxy
    change x ∈ MulAction.orbit H y at hxy
    obtain ⟨g,rfl⟩ := hxy
    exact lambdaPunctured_quotientCovering.map_smul g.val)

@[simp] theorem surfaceMap_chart (H : Subgroup Deck) (z : ℍ) :
    surfaceMap H (quotientChart H z) = lambdaPunctured z := rfl

theorem surfaceMap_cover (H : Subgroup Deck) : IsCoveringMap (surfaceMap H) :=
  lambdaPunctured_quotientCovering.isCoveringMap_of_comp (chartCover H) rfl

theorem surfaceMap_onto (H : Subgroup Deck) : Function.Surjective (surfaceMap H) := by
  intro y
  obtain ⟨z,hz⟩ := lambdaPunctured_quotientCovering.surjective y
  exact ⟨quotientChart H z,hz⟩

def punctures (μ : ℝ) : Set ℂ := disk \ {-(μ : ℂ), (μ : ℂ)}

/-- The independent geometric definition of the centered candidate.
The chart is the intermediate quotient in disk coordinates. No extremality
or comparison with other competitors appears in this definition. -/
structure Canonical (μ : ℝ) (h : ℂ → ℂ) : Prop where
  pos : 0 < μ
  lt_one : μ < 1
  data : Triple h (-(μ : ℂ)) (-(μ : ℂ)) (μ : ℂ)
  uniformization : ∃ q : ℍ → punctures μ,
    IsQuotientCoveringMap q H₂ ∧ ∀ z : ℍ, h (q z) = lambdaRatio z

variable {μ : ℝ} {h : ℂ → ℂ}

theorem Canonical.admissible (hc : Canonical μ h) : Admissible h :=
  hc.data.admissible

theorem Canonical.radius_eq (hc : Canonical μ h) : radius h = μ := by
  rw [hc.data.radius_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc.pos]

theorem Canonical.upper (hc : Canonical μ h) : A₂ ≤ μ := by
  have hb : BddBelow radii := ⟨0, by rintro _ ⟨g,_,rfl⟩; exact radius_nonneg g⟩
  exact csInf_le hb (show μ ∈ radii from ⟨h,hc.admissible,hc.radius_eq⟩)

theorem Canonical.no_mark (hc : Canonical μ h) (p : punctures μ) :
    h p ∈ ({0,1}ᶜ : Set ℂ) := by
  intro hv
  have hm : (p : ℂ) ∈ marked h := ⟨p.property.1,by simpa only [mem_insert_iff,
    mem_singleton_iff] using hv⟩
  apply p.property.2
  rcases hc.data.marked.mp hm with ha | hb | hs
  · exact Or.inl ha
  · exact Or.inl hb
  · exact Or.inr hs

def Canonical.restricted (hc : Canonical μ h) (p : punctures μ) : Omega :=
  ⟨h p,hc.no_mark p⟩

theorem Canonical.cover (hc : Canonical μ h) : IsCoveringMap hc.restricted := by
  obtain ⟨q,hq,hcomp⟩ := hc.uniformization
  apply lambdaPunctured_quotientCovering.isCoveringMap_of_comp hq
  funext z
  exact Subtype.ext (hcomp z)

/-- Independent of the infimum over all competitors. -/
def candidateRadii : Set ℝ := {μ | ∃ h, Canonical μ h}
def μ₂ : ℝ := sInf candidateRadii

theorem A₂_le_μ₂ (hex : candidateRadii.Nonempty) : A₂ ≤ μ₂ := by
  refine le_csInf hex ?_
  rintro μ ⟨h,hh⟩
  exact hh.upper
end Goldberg
