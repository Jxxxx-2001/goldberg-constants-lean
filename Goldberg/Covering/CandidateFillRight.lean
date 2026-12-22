import Goldberg.Covering.CandidateFillReflected
import Goldberg.Covering.CandidateGluing
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Schwarz reflection along the center axis of the fundamental cell. -/
noncomputable section
open Set UpperHalfPlane Filter
open scoped Topology ComplexConjugate
namespace Goldberg.Candidate.RightChart

variable {μ : ℝ} {p : ℂ → ℂ} {z : ℍ}

private theorem analytic_mirror {w : ℂ} (ha : AnalyticAt ℂ p (-conj w)) :
    AnalyticAt ℂ (fun v => conj (p (-conj v))) w := by
  have ht : Tendsto (fun v : ℂ => -conj v) (𝓝 w) (𝓝 (-conj w)) :=
    Complex.continuous_conj.neg.tendsto w
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ht.eventually ha.eventually_analyticAt] with v hv
  have hg : DifferentiableAt ℂ (fun x : ℂ => p (-x)) (conj v) :=
    hv.differentiableAt.comp (conj v) differentiableAt_id.neg
  simpa [Function.comp_def] using hg.conj_conj

variable (hc : RightChart μ p)
include hc

theorem P_continuous : ContinuousOn (P p) region := by
  let R := region ∩ {z : ℍ | 0 ≤ z.re}
  let L := region ∩ {z : ℍ | z.re ≤ 0}
  have hR : ContinuousOn (P p) R := by
    have h : ContinuousOn (fun z : ℍ => p z) R :=
      hc.h.continuous.comp continuous_coe.continuousOn fun _ hz => closed_mem hz.1 hz.2
    exact h.congr fun _ hz => P_of_right _ hz.2
  have hL : ContinuousOn (P p) L := by
    have h : ContinuousOn (fun z : ℍ => P p (J • z)) L :=
      hR.comp (continuous_const_smul J).continuousOn
        (fun _ hz => ⟨mirror_region hz.1,by simpa using hz.2⟩)
    apply (Complex.continuous_conj.comp_continuousOn h).congr
    intro w hw
    simp [hc.P_mirror hw.1]
  have hr : IsClosed R := region_closed.inter (isClosed_le continuous_const continuous_re)
  have hl : IsClosed L := region_closed.inter (isClosed_le continuous_re continuous_const)
  refine (hR.union_of_isClosed hL hr hl).mono ?_
  intro w hw
  exact (le_total 0 w.re).elim (fun e => Or.inl ⟨hw,e⟩) fun e => Or.inr ⟨hw,e⟩

theorem P_analytic_off (hz : z ∈ inner) (hx : z.re ≠ 0) :
    AnalyticAt ℂ (P p ∘ ofComplex) (z:ℂ) := by
  have hm : ∀ᶠ w in 𝓝 (z:ℂ), (ofComplex w : ℂ) = w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [ofComplex_apply_of_im_pos hw,coe_mk]
  rcases hx.lt_or_gt with h | h
  · have hr := hc.h.analytic _ (open_mem (mirror_inner hz) (by simpa using h))
    rw [coe_J_smul] at hr
    apply (analytic_mirror hr).congr
    have he : ∀ᶠ w in 𝓝 z, w.re < 0 := (continuous_re.tendsto z).eventually (gt_mem_nhds h)
    filter_upwards [hm,(tendsto_ofComplex z).eventually he] with w hw hn
    simp [P,hn.not_ge,coe_J_smul,hw]
  · apply (hc.h.analytic _ (open_mem hz h)).congr
    have he : ∀ᶠ w in 𝓝 z, 0 < w.re := (continuous_re.tendsto z).eventually (lt_mem_nhds h)
    filter_upwards [hm,(tendsto_ofComplex z).eventually he] with w hw hn
    rw [Function.comp_apply,P_of_right p hn.le,hw]

theorem P_analytic (hz : z ∈ inner) : AnalyticAt ℂ (P p ∘ ofComplex) (z:ℂ) := by
  by_cases hx : z.re = 0
  · refine CandidateFill.analyticAt_of_continuousOn_half_axis true (P p)
      (inner_open.mem_nhds hz) (hc.P_continuous.mono inner_sub) ?_
    intro w hw hn
    exact hc.P_analytic_off hw (by simpa [axis,hx] using hn)
  · exact hc.P_analytic_off hz hx

theorem cell : ∃ P : ℍ → ℂ, CellChart μ P ∧ ContinuousOn P region ∧
    ∀ z ∈ inner, AnalyticAt ℂ (P ∘ ofComplex) (z:ℂ) :=
  ⟨P p,hc.P_cell,hc.P_continuous,fun _ hz => hc.P_analytic hz⟩

end Goldberg.Candidate.RightChart
