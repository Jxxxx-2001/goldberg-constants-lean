import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Clopen

/-! A compact comparison principle with pointwise hypotheses only at
positive values. No global harmonic conjugate or connectivity of the
truncated region is needed. -/
noncomputable section
namespace Goldberg.Barrier
open Complex InnerProductSpace Filter Set Metric
open scoped Topology

private theorem harmonic_flat {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z)
    (hmax : IsLocalMax f z) : ∀ᶠ w in 𝓝 z, f w = f z := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hf.eventually
  obtain ⟨g,hg,he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd f (ball z r) from fun w hw => h hw)
  let G (w : ℂ) := Complex.exp (g w)
  have hb : ∀ᶠ w in 𝓝 z, w ∈ ball z r := ball_mem_nhds z hr
  have hn {w} (hw : w ∈ ball z r) : ‖G w‖ = Real.exp (f w) := by
    change ‖Complex.exp (g w)‖ = _
    rw [Complex.norm_exp,← he hw]
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ G w := by
    filter_upwards [hb] with w hw
    exact (hg w hw).differentiableAt.cexp
  have hm : IsLocalMax (norm ∘ G) z := by
    change ∀ᶠ w in 𝓝 z, ‖G w‖ ≤ ‖G z‖
    filter_upwards [hb,show ∀ᶠ w in 𝓝 z, f w ≤ f z from hmax] with w hw hle
    rw [hn hw,hn (mem_ball_self hr)]
    exact Real.exp_le_exp.mpr hle
  filter_upwards [hb, Complex.norm_eventually_eq_of_isLocalMax hd hm] with w hw hw'
  rwa [hn hw, hn (mem_ball_self hr), Real.exp_eq_exp] at hw'

/-- For a continuous function on a compact subset of the complex plane,
it suffices to check interior harmonicity at all points of positive value. -/
theorem harmonic_nonpos {f : ℂ → ℝ} {K : Set ℂ} (hk : IsCompact K)
    (hf : ContinuousOn f K)
    (hi : ∀ z ∈ K, 0 < f z → K ∈ 𝓝 z ∧ HarmonicAt f z) : ∀ z ∈ K, f z ≤ 0 := by
  intro z hz
  by_contra! h
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn ⟨z,hz⟩ hf
  let M := {y ∈ K | f y = f x}
  have hclosed : IsClosed M := hk.isClosed.isClosed_eq hf continuousOn_const
  have hopen : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,he⟩
    obtain ⟨hK,hh⟩ := hi y hy (he.symm ▸ h.trans_le (hmax hz))
    have hm : IsLocalMax f y := by
      change ∀ᶠ w in 𝓝 y, f w ≤ f y
      filter_upwards [hK] with w hw
      rw [he]
      exact hmax hw
    filter_upwards [hK,harmonic_flat hh hm] with w hw he'
    exact ⟨hw,he'.trans he⟩
  have hu : M = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨x,hx,rfl⟩
  have hc : IsCompact M := hk.of_isClosed_subset hclosed (fun _ h => h.1)
  rw [hu] at hc
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)
    (isCompact_univ_iff.mp hc)
end Goldberg.Barrier
