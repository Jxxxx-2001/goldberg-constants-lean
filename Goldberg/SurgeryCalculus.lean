import Goldberg.SurgeryMultipliers
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Tactic.Linarith

/-! Holomorphic substitution in a complex Banach algebra. One lifted
series works simultaneously at every contractive scalar character. -/
noncomputable section
namespace Goldberg.Surgery
open FormalMultilinearSeries Metric Filter
open scoped Topology NNReal

section
variable {E : Type} [NormedRing E] [NormOneClass E] [NormedAlgebra ℂ E] [CompleteSpace E]
variable {c : ℂ} {R : ℝ} {g : ℂ → ℂ}

omit [CompleteSpace E] in
theorem radius_transfer (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p.radius ≤ (ofScalars E p.coeff).radius := by
  apply radius_le_of_le
  intro n
  rw [ofScalars_norm]
  have h := (p n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at h
  exact h

theorem lift_scalar (hg : DifferentiableOn ℂ g (ball c R))
    {z : E} (hz : ‖z - algebraMap ℂ E c‖ < R) :
    ∃ G : E → E, AnalyticAt ℂ G z ∧
      ∀ᶠ u in 𝓝 z, ∀ e : E →ₐ[ℂ] ℂ, Continuous e →
        (∀ v, ‖e v‖ ≤ ‖v‖) → e (G u) = g (e u) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have h0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  let s : ℝ≥0 := ⟨r,h0.le⟩
  let a := algebraMap ℂ E c
  let p := cauchyPowerSeries g c r
  have hf : HasFPowerSeriesOnBall g p c s :=
    (hg.mono (closedBall_subset_ball hr')).hasFPowerSeriesOnBall (R := s) h0
  let q := ofScalars E p.coeff
  have hqr : (s : ENNReal) ≤ q.radius := hf.r_le.trans (radius_transfer p)
  have hmem {w : E} (hw : ‖w - a‖ < r) : w-a ∈ eball 0 q.radius := by
    apply eball_subset_eball hqr
    rw [Metric.eball_coe,mem_ball_zero_iff]
    exact hw
  refine ⟨fun w => q.sum (w-a),?_,?_⟩
  · have hpos := lt_of_lt_of_le (show (0:ENNReal) < s by exact_mod_cast (show 0 < s from h0)) hqr
    have h1 : AnalyticAt ℂ (fun u : E => u - a) z := analyticAt_id.sub analyticAt_const
    exact ((q.hasFPowerSeriesOnBall hpos).analyticAt_of_mem (hmem hr)).comp_of_eq h1 rfl
  · filter_upwards [Metric.ball_mem_nhds z (sub_pos.mpr hr)] with u hu
    have h1 : ‖u-a‖ < r := by
      have h2 := dist_triangle u z a
      have h3 := mem_ball.mp hu
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at h2
      rw [dist_eq_norm] at h3
      change ‖z-a‖ < r at hr
      linarith
    intro e he hn
    have hev : e (u-a) = e u - c := by simp [a]
    have h2 : e u ∈ eball c s := by
      rw [Metric.eball_coe,mem_ball,dist_eq_norm,← hev]
      exact (hn _).trans_lt h1
    apply ((q.hasSum (hmem h1)).map e he).unique
    apply (hf.hasSum_sub h2).congr_fun
    intro n
    simp only [Function.comp_apply,q,ofScalars_apply_eq,map_smul,map_pow,hev,
      apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm]

variable [NormedAlgebra ℝ E] [IsScalarTower ℝ ℂ E] {ρ r : ℝ}

def Characters (T : TraceSpace E c ρ r) : Prop :=
  ∀ w ∈ overlap c ρ r, ∃ e : E →ₐ[ℂ] ℂ, (∀ v, T.e w v = e v) ∧
    ∀ v, ‖e v‖ ≤ ‖v‖

end

-- Keep the existing instance arguments and their order at the theorem boundary.

theorem Characters.compositions {E : Type} [NormedRing E] [NormOneClass E]
    [NormedAlgebra ℂ E] [CompleteSpace E] {c : ℂ} {R : ℝ}
    [NormedAlgebra ℝ E] [IsScalarTower ℝ ℂ E] {ρ r : ℝ} {T : TraceSpace E c ρ r}
    (ht : Characters T) {a : ℂ}
    (hz : ‖T.z - algebraMap ℂ E a‖ < R) : T.Compositions (ball a R) := by
  intro g hg
  obtain ⟨G,hG,he⟩ := lift_scalar hg hz
  refine ⟨G,hG.restrictScalars,?_⟩
  filter_upwards [he] with u hu
  intro w hw
  obtain ⟨e,he',hn⟩ := ht w hw
  have hc : Continuous e := by
    have h : (fun v => T.e w v) = ⇑e := funext he'
    rw [← h]
    exact (T.e w).continuous
  rw [he',he']
  exact hu e hc hn

theorem Characters.multipliers {E : Type} [NormedRing E] [NormOneClass E]
    [NormedAlgebra ℂ E] [CompleteSpace E] {c : ℂ}
    [NormedAlgebra ℝ E] [IsScalarTower ℝ ℂ E] {ρ r : ℝ} {T : TraceSpace E c ρ r}
    (ht : Characters T) : T.Multipliers := by
  intro u
  refine ⟨ContinuousLinearMap.mul ℝ E u,?_⟩
  intro v w hw
  obtain ⟨e,he,_⟩ := ht w hw
  change T.e w (u*v) = _
  rw [he,he,he,map_mul]

end Goldberg.Surgery
