import Goldberg.Variation.SurgeryOuterSeries
import Goldberg.Variation.SurgeryOuterOperator

/-! A joint real-analytic chart on the marked points follows from continuous
linear coefficient maps. The input curve need only be analytic at zero. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] ℂ} {O : ℂ → E →L[ℝ] ℂ} {c p : ℂ} {ρ : ℝ}

theorem coeff_norm (ha : ∀ x, Summable (fun n => ‖A n x‖))
    (hb : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖) : ∀ n, ‖A n‖ ≤ 1 := by
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  simpa using ((ha x).sum_le_tsum {n} (fun k _ => norm_nonneg (A k x))).trans (hb x)

private theorem outside_holo_aux (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (hA : ∀ n, ‖A n‖ ≤ 1) (hz : p ∈ collar c ρ) :
    AnalyticAt ℂ (fun w => -evalSeries A (ρ / (w-c)) +
      w^2 • evalSeries (conjCoeff A) (reflectedRatio c ρ w)) p := by
  have hi : ρ < ‖p-c‖ := by simpa [mem_closedBall,dist_eq_norm] using hz.2
  have hp' := mem_disk.mp hz.1
  have hn : p-c ≠ 0 := norm_ne_zero_iff.mp (hp.trans hi).ne'
  have h₁ : ‖(ρ:ℂ)/(p-c)‖ < 1 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_lt_one (hp.trans hi)).mpr hi
  have h₂ := ratio_inside hp hr hp'.le
  have hl : AnalyticAt ℂ (fun w => (ρ:ℂ)/(w-c)) p :=
    (analyticAt_const (v := (ρ:ℂ))).div (analyticAt_id.sub (analyticAt_const (v := c))) hn
  have hr' : AnalyticAt ℂ (reflectedRatio c ρ) p :=
    ((analyticAt_const (v := (ρ:ℂ))).mul analyticAt_id).div
      ((analyticAt_const (v := (1:ℂ))).sub ((analyticAt_const (v := conj c)).mul analyticAt_id))
      (ratio_den_ne (by linarith) hp'.le)
  have ha := (evalSeries_analytic hA h₁).comp (f := fun w => (ρ:ℂ)/(w-c)) (x := p) hl
  have hb := (evalSeries_analytic (conjCoeff_le hA) h₂).comp (f := reflectedRatio c ρ)
    (x := p) hr'
  have hw : AnalyticAt ℂ (fun w : ℂ => w^2) p := analyticAt_id.pow 2
  exact ha.neg.add (hw.smul hb)

theorem outside_holo (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (hA : ∀ n, ‖A n‖ ≤ 1)
    (he : ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ → ∀ x, O w x = outerSeries c ρ (fun n => A n x) w) :
    AnalyticOnNhd ℂ O (collar c ρ) := by
  intro z hz
  apply (outside_holo_aux hp hr hA hz).congr
  filter_upwards [(collar_open c ρ).mem_nhds hz] with w hw
  have hi : ρ < ‖w-c‖ := by simpa [mem_closedBall,dist_eq_norm] using hw.2
  have hw' := mem_disk.mp hw.1
  have h₁ : ‖(ρ:ℂ)/(w-c)‖ < 1 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_lt_one (hp.trans hi)).mpr hi
  have h₂ := ratio_inside hp hr hw'.le
  apply ContinuousLinearMap.ext
  intro x
  rw [he w hw'.le hi.le x,outerSeries,reflectedValue,reflect_conj_series,
    add_apply,neg_apply,
    smul_apply,evalSeries_apply hA h₁,
    evalSeries_apply (conjCoeff_le hA) h₂]
  rfl

theorem outside_analytic {f : ℂ → ℂ} {R : ℝ} (hp : 0 < ρ) (hρ : ρ < R)
    (hr : ‖c‖ + R < 1) (hav : ∀ w ∈ closedBall c R, f w ∉ ({0,1} : Set ℂ))
    (ha : ∀ x, Summable (fun n => ‖A n x‖)) (hb : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖)
    (he : ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ → ∀ x, O w x = outerSeries c ρ (fun n => A n x) w)
    (β : ℂ) (q : E) {v : ℝ → E} (hv : AnalyticAt ℝ v 0) (hz : p ∈ marked f) :
    AnalyticAt ℝ (exterior β q O v) (0,p) := by
  have hm : p ∈ collar c ρ := by
    refine ⟨hz.1,?_⟩
    intro he'
    apply hav p (closedBall_subset_closedBall hρ.le he')
    simpa only [mem_insert_iff,mem_singleton_iff] using hz.2
  exact analytic_exterior (outside_holo hp (by linarith) (coeff_norm ha hb) he p hm) β q hv

end Goldberg.Surgery
