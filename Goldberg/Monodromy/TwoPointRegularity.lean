import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected

open Complex Set Metric Filter Function
open scoped Topology

namespace Goldberg.TwoPoint

/-- Away from its center, a nonconstant holomorphic function locally omits the
center value. The two witness values may lie outside the set on which a lift is known. -/
private theorem eventually_avoids_value {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    {x y z : ℂ} (hx : x ∈ D) (hy : y ∈ D) (hxy : f x ≠ f y) (hz : z ∈ D) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ f z := by
  by_contra hn
  have hfreq : ∃ᶠ w in 𝓝[≠] z, f w = f z := hn
  have he : EqOn f (fun _ => f z) D :=
    (hf.analyticOnNhd hD).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const hc hz hfreq
  exact hxy ((he hx).trans (he hy).symm)

/-- Zeros of the derivative of a nonconstant holomorphic function are isolated. -/
private theorem eventually_regular {h : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hh : DifferentiableOn ℂ h D)
    {x y z : ℂ} (hx : x ∈ D) (hy : y ∈ D) (hxy : h x ≠ h y) (hz : z ∈ D) :
    ∀ᶠ w in 𝓝[≠] z, deriv h w ≠ 0 := by
  by_contra hn
  have hfreq : ∃ᶠ w in 𝓝[≠] z, deriv h w = 0 := hn
  have he := ((hh.deriv hD).analyticOnNhd hD).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hc hz hfreq
  exact hxy (hD.is_const_of_deriv_eq_zero hc hh he hx hy)

/-- A continuous factor of a nonconstant holomorphic map through a nonconstant
holomorphic map is holomorphic. No hypothesis on the critical values is required. -/
theorem holomorphic_continuous_lift {D E U : Set ℂ} {g h f : ℂ → ℂ}
    (hD : IsOpen D) (hcD : IsPreconnected D) (hE : IsOpen E) (hcE : IsPreconnected E)
    (hU : IsOpen U) (hUD : U ⊆ D) (hg : ContinuousOn g U) (hgm : MapsTo g U E)
    (hf : DifferentiableOn ℂ f D) (hh : DifferentiableOn ℂ h E)
    {x y p q : ℂ} (hx : x ∈ D) (hy : y ∈ D) (hxy : f x ≠ f y)
    (hp : p ∈ E) (hq : q ∈ E) (hpq : h p ≠ h q) (he : EqOn (h ∘ g) f U) :
    DifferentiableOn ℂ g U := by
  intro z hz
  have hzU := hU.mem_nhds hz
  have hex : ∀ᶠ w in 𝓝[≠] z, w ∈ U := mem_nhdsWithin_of_mem_nhds hzU
  have hfne := eventually_avoids_value hD hcD hf hx hy hxy (hUD hz)
  have hgne : ∀ᶠ w in 𝓝[≠] z, g w ≠ g z := by
    filter_upwards [hfne,hex] with w hfw hw
    intro he'
    apply hfw
    calc
      f w = h (g w) := (he hw).symm
      _ = h (g z) := congrArg h he'
      _ = f z := he hz
  have hgcont := hg.continuousAt hzU
  have hlim : Tendsto g (𝓝[≠] z) (𝓝[≠] (g z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hgcont.tendsto.mono_left nhdsWithin_le_nhds, hgne⟩
  have hreg := hlim.eventually (eventually_regular hE hcE hh hp hq hpq (hgm hz))
  have hdiff : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ g w := by
    filter_upwards [hex,hreg] with w hw hr
    exact (HasDerivAt.of_comp_left (hg.continuousAt (hU.mem_nhds hw))
      (hh.differentiableAt (hE.mem_nhds (hgm hw))).hasDerivAt
      (hf.differentiableAt (hD.mem_nhds (hUD hw))).hasDerivAt hr
      (he.eventuallyEq_of_mem (hU.mem_nhds hw))).differentiableAt
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hdiff hgcont).differentiableAt.differentiableWithinAt

end Goldberg.TwoPoint
