import Goldberg.Monodromy.TraceGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Single-valued normalization of a strip lift on an annulus. -/
noncomputable section
namespace Goldberg.Outer
open Complex Set Filter
open scoped Topology

def ann : Set ℂ := {z | ‖z‖ ∈ Ioo 0.0255 1}
def strip : Set ℂ := exp ⁻¹' ann
def period : ℂ := 2 * Real.pi * I

theorem ann_open : IsOpen ann :=
  isOpen_Ioo.preimage continuous_norm

theorem strip_open : IsOpen strip :=
  ann_open.preimage continuous_exp

@[simp] theorem strip_add_iff (z : ℂ) :
    z + period ∈ strip ↔ z ∈ strip := by
  change exp (z + 2 * Real.pi * I) ∈ ann ↔ exp z ∈ ann
  rw [Complex.exp_periodic z]

theorem ann_ne {z : ℂ} (hz : z ∈ ann) : z ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 0.0255) hz.1)

theorem log_mem {z : ℂ} (hz : z ∈ ann) : log z ∈ strip := by
  change exp (log z) ∈ ann
  rwa [exp_log (ann_ne hz)]

theorem periodic_quotient {D : ℂ → ℂ}
    (hD : ∀ z ∈ strip, DifferentiableAt ℂ D z)
    (h : ∀ z ∈ strip, D (z + period) = D z) :
    ∀ z ∈ ann, DifferentiableAt ℂ (fun x => D (log x)) z := by
  classical
  have hp : Function.Periodic (strip.indicator D) period := by
    intro z
    by_cases hz : z ∈ strip
    · rw [indicator_of_mem ((strip_add_iff z).2 hz), indicator_of_mem hz, h z hz]
    rw [indicator_of_notMem (mt (strip_add_iff z).1 hz), indicator_of_notMem hz]
  have hp' {a b : ℂ} (ha : a ∈ strip) (hb : b ∈ strip) (he : exp a = exp b) : D a = D b := by
    obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hh := hp.zsmul n b
    rw [zsmul_eq_mul, show b + n * period = a from e.symm,
      indicator_of_mem ha, indicator_of_mem hb] at hh
    exact hh
  intro z hz
  have hn := ann_ne hz
  let b (w : ℂ) := log (w/z) + log z
  have hb : DifferentiableAt ℂ b z := by
    have hsl : z/z ∈ slitPlane := by simp [div_self hn]
    exact (((differentiableAt_log hsl).comp (f := fun w : ℂ => w/z) z ((differentiableAt_id (𝕜 := ℂ) (x := z)).div_const z))).add_const _
  have hEq (w : ℂ) (hw : w ∈ ann) : exp (b w) = w := by
    rw [show b w = log (w/z) + log z from rfl, exp_add, exp_log (div_ne_zero (ann_ne hw) hn),
      exp_log hn,div_mul_cancel₀ _ hn]
  have hmem (w : ℂ) (hw : w ∈ ann) : b w ∈ strip := by
    change exp (b w) ∈ ann
    rwa [hEq w hw]
  apply ((hD _ (hmem z hz)).comp z hb).congr_of_eventuallyEq
  filter_upwards [ann_open.mem_nhds hz] with w hw
  exact hp' (log_mem hw) (hmem w hw) ((exp_log (ann_ne hw)).trans (hEq w hw).symm)

def channel (K : ℝ) (u : ℂ) :=
  (↑(Real.pi / Real.arcosh K) : ℂ) * I * log u

theorem channel_shift {K : ℝ} (hK : 1 < K) {u : ℂ} (hu : 0 < u.im) :
    channel K (↑(Real.exp (2*Real.arcosh K)) * u) = channel K u + period := by
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  have hn' := ofReal_ne_zero.mpr (Real.arcosh_pos hK).ne'
  unfold channel period
  rw [log_ofReal_mul (Real.exp_pos _) hn,Real.log_exp,ofReal_mul,ofReal_div,ofReal_ofNat]
  field_simp
  ring

theorem channel_norm {K : ℝ} (hK : 1 < K) {u : ℂ} (hu : 0 < u.im) :
    ‖exp (channel K u)‖ ∈ Ioo (innerRadius K) 1 := by
  have harg : 0 < u.arg := (arg_nonneg_iff.mpr hu.le).lt_of_ne (by
    intro h
    have hh := norm_mul_sin_arg u
    rw [← h, Real.sin_zero, mul_zero] at hh
    linarith)
  have harg' := arg_lt_pi_iff.mpr (Or.inr hu.ne')
  have ha := Real.arcosh_pos hK
  have hp := Real.pi_pos
  have e : (channel K u).re = -(Real.pi / Real.arcosh K) * u.arg := by
    simp [channel,Complex.mul_re,Complex.mul_im,log_im]
  rw [norm_exp,e,mem_Ioo,innerRadius,Real.exp_lt_exp,Real.exp_lt_one_iff]
  constructor
  · rw [neg_mul,neg_lt_neg_iff,div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by nlinarith) ha
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) harg

theorem annulus_of_dilation {K : ℝ} (hK : 1 < K) {F : ℂ → ℂ}
    (hf : ∀ z ∈ strip, DifferentiableAt ℂ F z)
    (hm : ∀ z ∈ strip, 0 < (F z).im)
    (he : ∀ z ∈ strip, F (z + period) = ↑(Real.exp (2 * Real.arcosh K)) * F z) :
    AnnulusLift K := by
  let D (z : ℂ) := channel K (F z) - z
  have hD (z : ℂ) (hz : z ∈ strip) : DifferentiableAt ℂ D z := by
    have hs := mem_slitPlane_iff.mpr (Or.inr (hm z hz).ne')
    exact (((differentiableAt_log hs).comp z (hf z hz)).const_mul _).sub (differentiableAt_id (𝕜 := ℂ) (x := z))
  have hp (z : ℂ) (hz : z ∈ strip) : D (z + period) = D z := by
    dsimp only [D]
    rw [he z hz,channel_shift hK (hm z hz),add_sub_add_right_eq_sub]
  refine ⟨fun z => D (log z), periodic_quotient hD hp, ?_⟩
  intro z hz
  change z ∈ ann at hz
  have e : z * exp (D (log z)) = exp (channel K (F (log z))) := by
    dsimp only [D]
    rw [exp_sub, exp_log (ann_ne hz),mul_div_cancel₀ _ (ann_ne hz)]
  rw [e]
  exact channel_norm hK (hm _ (log_mem hz))

end Goldberg.Outer
