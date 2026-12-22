import Goldberg.Definitions.Cover
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-! Analytic descent through the subgroup quotient and filling through a
nonconstant local cusp chart, even before the latter is known unramified. -/
noncomputable section
open Set Topology UpperHalfPlane Filter Metric
open scoped Manifold
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg.CandidateFill

variable {μ : ℝ} {q : ℍ → punctures μ} {h u : ℂ → ℂ}

abbrev coord {μ : ℝ} (q : ℍ → punctures μ) (τ : ℍ) : ℂ := q τ

theorem descends (hq : IsQuotientCoveringMap q H₂) :
    ∃ h : ℂ → ℂ, ∀ τ, h (coord q τ) = lambdaRatio τ := by
  classical
  let h : ℂ → ℂ := fun w => if hw : w ∈ punctures μ then
    lambdaRatio (hq.surjective ⟨w,hw⟩).choose else 0
  refine ⟨h,fun τ => ?_⟩
  have he : q (hq.surjective (q τ)).choose = q τ := (hq.surjective (q τ)).choose_spec
  obtain ⟨g,hg⟩ := hq.apply_eq_iff_mem_orbit.mp he
  change g.val • τ = _ at hg
  simp [h,coord]
  rw [← hg]
  exact congrArg Subtype.val (lambdaPunctured_quotientCovering.map_smul g.val (e := τ))

theorem descent_omits (hq : IsQuotientCoveringMap q H₂)
    (he : ∀ τ, h (coord q τ) = lambdaRatio τ) :
    ∀ w ∈ punctures μ, h w ≠ 0 ∧ h w ≠ 1 := by
  intro w hw
  obtain ⟨τ,hτ⟩ := hq.surjective ⟨w,hw⟩
  have e : coord q τ = w := congrArg Subtype.val hτ
  rw [← e,he]
  exact ⟨lambdaRatio_ne_zero τ,lambdaRatio_ne_one τ⟩

theorem coord_regular (hq : IsQuotientCoveringMap q H₂) (hd : MDiff (coord q)) (τ : ℍ) :
    deriv (coord q ∘ ofComplex) (τ:ℂ) ≠ 0 := by
  have ha := (UpperHalfPlane.mdifferentiable_iff.mp hd).analyticOnNhd
    isOpen_upperHalfPlaneSet (τ:ℂ) τ.im_pos
  obtain ⟨U,hU,hsep⟩ := hq.disjoint τ
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
  refine ⟨((↑) : ℍ → ℂ) '' U, isOpenEmbedding_coe.image_mem_nhds.mpr hU, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  have hxy : q x = q y := by
    apply Subtype.ext
    simpa only [coord,Function.comp_apply,ofComplex_apply] using he
  obtain ⟨g,hg⟩ := hq.apply_eq_iff_mem_orbit.mp hxy
  have h1 : g = 1 := hsep g ⟨x,⟨y,hy,hg⟩,hx⟩
  have hyx : y = x := by simpa [h1] using hg
  exact congrArg UpperHalfPlane.coe hyx.symm

theorem descent_analytic (hq : IsQuotientCoveringMap q H₂) (hd : MDiff (coord q))
    (he : ∀ τ, h (coord q τ) = lambdaRatio τ) :
    AnalyticOnNhd ℂ h (punctures μ) := by
  intro w hw
  obtain ⟨τ,hτ⟩ := hq.surjective ⟨w,hw⟩
  have e : (coord q ∘ ofComplex) (τ:ℂ) = w := by
    rw [Function.comp_apply,ofComplex_apply]
    exact congrArg Subtype.val hτ
  have ha := (UpperHalfPlane.mdifferentiable_iff.mp hd).analyticOnNhd
    isOpen_upperHalfPlaneSet (τ:ℂ) τ.im_pos
  rw [← e, ← analyticAt_comp_iff_of_deriv_ne_zero ha (coord_regular hq hd τ)]
  rw [show h ∘ (coord q ∘ ofComplex) = lambdaRatio ∘ ofComplex from funext fun z => he _]
  exact (UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable).analyticOnNhd
    isOpen_upperHalfPlaneSet (τ:ℂ) τ.im_pos

theorem disk_zero : (0 : ℂ) ∈ disk := by simp

theorem near_zero : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ disk ∧ w ≠ 0 :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (disk_open.mem_nhds disk_zero)) self_mem_nhdsWithin

/-- The central value of a holomorphic cusp chart must be one of the two
punctures, since a regular interior value would be sent to 0 or 1. -/
theorem cusp_endpoint (hd : AnalyticOnNhd ℂ h (punctures μ))
    (ho : ∀ w ∈ punctures μ, h w ≠ 0 ∧ h w ≠ 1)
    (hu : AnalyticAt ℂ u 0) (hi : u 0 ∈ disk)
    {b : ℂ} (hb : b = 0 ∨ b = 1) (hl : Tendsto (h ∘ u) (𝓝[≠] 0) (𝓝 b)) :
    u 0 ∈ ({-(μ:ℂ),(μ:ℂ)} : Set ℂ) := by
  by_contra hne
  have hw : u 0 ∈ punctures μ := ⟨hi,hne⟩
  have ht := (hd _ hw).continuousAt.tendsto.comp hu.continuousAt.tendsto
  have he : h (u 0) = b := tendsto_nhds_unique (ht.mono_left nhdsWithin_le_nhds) hl
  rcases hb with rfl | rfl
  · exact (ho _ hw).1 he
  · exact (ho _ hw).2 he

/-- An analytic chart, nonconstant at its center, transfers a punctured limit
from the parameter plane back to its image by the open mapping theorem. -/
theorem transfer_limit {b : ℂ} (hu : AnalyticAt ℂ u 0)
    (hneq : ∀ᶠ w in 𝓝[≠] (0:ℂ), u w ≠ u 0)
    (hl : Tendsto (h ∘ u) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto h (𝓝[≠] (u 0)) (𝓝 b) := by
  have hopen : 𝓝 (u 0) ≤ Filter.map u (𝓝 0) := by
    apply hu.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro he
    obtain ⟨w,hw,heq⟩ := (hneq.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hw heq
  intro V hV
  apply eventually_nhdsWithin_iff.mpr
  have ev : ∀ᶠ w in 𝓝[≠] (0:ℂ), h (u w) ∈ V := hl hV
  apply Filter.Eventually.filter_mono hopen
  rw [eventually_map]
  filter_upwards [eventually_nhdsWithin_iff.mp ev] with w hw hn
  exact hw (show w ≠ 0 from fun he => hn (congrArg u he))

end Goldberg.CandidateFill
