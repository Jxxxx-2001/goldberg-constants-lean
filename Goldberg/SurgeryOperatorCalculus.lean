import Goldberg.SurgeryCalculus
import Goldberg.SurgeryInverse
import Goldberg.SurgeryTraceSpace

/-! Analytic substitution from a contractive bilinear multiplication on a
trace space. We take powers in the algebra of bounded operators. Evaluation
at the constant trace recovers the substituted vector. -/
noncomputable section
namespace Goldberg.Surgery
open FormalMultilinearSeries Metric Filter
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    [CompleteSpace E] {c : ℂ} {R : ℝ}

theorem operator_substitution {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball c R))
    (M : E →L[ℂ] E →L[ℂ] E) (hm : ‖M‖ ≤ 1) (b z : E) (hz : ‖z - c • b‖ < R) :
    ∃ G : E → E, AnalyticAt ℂ G z ∧
      ∀ᶠ u in 𝓝 z, ∀ e : E →L[ℂ] ℂ, e b = 1 → (∀ v, ‖e v‖ ≤ ‖v‖) →
        (∀ x y, e (M x y) = e x * e y) → e (G u) = g (e u) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have h0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  let s : ℝ≥0 := ⟨r,h0.le⟩
  let a := c • b
  let p := cauchyPowerSeries g c r
  have hf : HasFPowerSeriesOnBall g p c s :=
    (hg.mono (closedBall_subset_ball hr')).hasFPowerSeriesOnBall (R := s) h0
  let q := ofScalars (E →L[ℂ] E) p.coeff
  let J : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E b
  have hqr : (s : ENNReal) ≤ q.radius := hf.r_le.trans (radius_transfer p)
  have hmem {w : E} (hw : ‖w - a‖ < r) : M (w-a) ∈ eball 0 q.radius := by
    apply eball_subset_eball hqr
    rw [Metric.eball_coe,mem_ball_zero_iff]
    exact (M.le_of_opNorm_le hm _).trans_lt (by rw [one_mul]; exact hw)
  refine ⟨fun w => J (q.sum (M (w-a))),?_,?_⟩
  · have hpos := lt_of_lt_of_le (show (0:ENNReal) < s by exact_mod_cast (show 0 < s from h0)) hqr
    have h1 : AnalyticAt ℂ (fun u : E => u - a) z := analyticAt_id.sub analyticAt_const
    have h2 : AnalyticAt ℂ (fun u : E => M (u-a)) z := (M.analyticAt _).comp h1
    exact (J.analyticAt _).comp (((q.hasFPowerSeriesOnBall hpos).analyticAt_of_mem
      (hmem hr)).comp_of_eq h2 rfl)
  · filter_upwards [Metric.ball_mem_nhds z (sub_pos.mpr hr)] with u hu
    have h1 : ‖u-a‖ < r := by
      have h2 := dist_triangle u z a
      have h3 := mem_ball.mp hu
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at h2
      rw [dist_eq_norm] at h3
      change ‖z-a‖ < r at hr
      linarith
    intro e he hn hmul
    have hev : e (u-a) = e u - c := by simp [a,he]
    have h2 : e u ∈ eball c s := by
      rw [Metric.eball_coe,mem_ball,dist_eq_norm,← hev]
      exact (hn _).trans_lt h1
    have hpow (n : ℕ) : e ((M (u-a) ^ n) b) = (e u - c) ^ n := by
      induction n with
      | zero => simp [he]
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp,hmul,ih,hev,pow_succ']
    apply ((q.hasSum (hmem h1)).map (e.comp J) (e.comp J).continuous).unique
    apply (hf.hasSum_sub h2).congr_fun
    intro n
    simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,q,ofScalars_apply_eq,
      map_smul,apply_eq_pow_smul_coeff,smul_eq_mul]
    change p.coeff n * e ((M (u-a) ^ n) b) = (e u - c)^n * p.coeff n
    rw [hpow,mul_comm]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ρ r : ℝ}

theorem TraceSpace.operator_compositions (T : TraceSpace E c ρ r)
    (M : E →L[ℂ] E →L[ℂ] E) (hm : ‖M‖ ≤ 1) (b : E) (hz : ‖T.z - c • b‖ < R)
    (e : ℂ → E →L[ℂ] ℂ)
    (he : ∀ w ∈ overlap c ρ r, ∀ x, T.e w x = e w x)
    (hb : ∀ w ∈ overlap c ρ r, e w b = 1)
    (hn : ∀ w ∈ overlap c ρ r, ∀ x, ‖e w x‖ ≤ ‖x‖)
    (hM : ∀ w ∈ overlap c ρ r, ∀ x y, e w (M x y) = e w x * e w y) :
    T.Compositions (ball c R) := by
  intro g hg
  obtain ⟨G,hG,h⟩ := operator_substitution hg M hm b T.z hz
  refine ⟨G,hG.restrictScalars,?_⟩
  filter_upwards [h] with u hu
  intro w hw
  rw [he w hw,he w hw]
  exact hu (e w) (hb w hw) (hn w hw) (hM w hw)

end Goldberg.Surgery
#print axioms Goldberg.Surgery.TraceSpace.operator_compositions
