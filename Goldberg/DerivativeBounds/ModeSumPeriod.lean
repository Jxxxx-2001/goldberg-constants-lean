import Goldberg.DerivativeBounds.ModeSumChart
import Goldberg.DerivativeBounds.ModeSumModels

/-! Holomorphic descent for arbitrary inner radii. -/
noncomputable section
namespace Goldberg.Annular
open Set Complex
open Outer (period)
open scoped Topology
variable {J : ℝ} {D : ℂ → ℂ}

theorem log_in_band (hj : 0 < J) {z : ℂ} (hz : ‖z‖ ∈ Ioo J 1) : log z ∈ band J := by
  change ‖exp (log z)‖ ∈ Ioo J 1
  rwa [exp_log (norm_pos_iff.mp (hj.trans hz.1))]

theorem band_shift (J : ℝ) (x : ℂ) : x + period ∈ band J ↔ x ∈ band J := by
  change ‖exp (x + 2 * Real.pi * I)‖ ∈ Ioo J 1 ↔ ‖exp x‖ ∈ Ioo J 1
  rw [Complex.exp_periodic]

theorem band_eq (hper : ∀ x ∈ band J, D (x + period) = D x)
    {x y : ℂ} (hx : x ∈ band J) (hy : y ∈ band J) (he : exp x = exp y) : D x = D y := by
  classical
  have hp : Function.Periodic ((band J).indicator D) period := by
    intro z
    by_cases hz : z ∈ band J
    · rw [indicator_of_mem ((band_shift J z).2 hz),indicator_of_mem hz,hper z hz]
    rw [indicator_of_notMem (mt (band_shift J z).1 hz),indicator_of_notMem hz]
  obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh := hp.zsmul n y
  rw [zsmul_eq_mul, show y + n * period = x from e.symm,
    indicator_of_mem hx, indicator_of_mem hy] at hh
  exact hh

theorem descend_holo (hj : 0 < J) (hD : ∀ x ∈ band J, DifferentiableAt ℂ D x)
    (hper : ∀ x ∈ band J, D (x + period) = D x) :
    HolAnn J (fun z => D (log z)) := by
  intro z hz
  have hn := norm_pos_iff.mp (hj.trans hz.1)
  let b (w : ℂ) := log (w/z) + log z
  have hb : DifferentiableAt ℂ b z := by
    have hsl : z/z ∈ slitPlane := by simp [div_self hn]
    exact (((differentiableAt_log hsl).comp (f := fun w : ℂ => w/z) z
      ((differentiableAt_id (𝕜 := ℂ) (x := z)).div_const z))).add_const _
  have hEq (w : ℂ) (hw : ‖w‖ ∈ Ioo J 1) : exp (b w) = w := by
    have hw₀ := norm_pos_iff.mp (hj.trans hw.1)
    rw [show b w = log (w/z) + log z from rfl,exp_add,exp_log (div_ne_zero hw₀ hn),
      exp_log hn,div_mul_cancel₀ _ hn]
  have hmem (w : ℂ) (hw : ‖w‖ ∈ Ioo J 1) : b w ∈ band J := by
    change ‖exp (b w)‖ ∈ Ioo J 1
    rwa [hEq w hw]
  apply ((hD _ (hmem z hz)).comp z hb).congr_of_eventuallyEq
  filter_upwards [(continuous_norm.continuousAt (x := z)).eventually
    (isOpen_Ioo.mem_nhds hz)] with w hw
  have hw₀ := norm_pos_iff.mp (hj.trans hw.1)
  exact band_eq hper (log_in_band hj hw) (hmem w hw) ((exp_log hw₀).trans (hEq w hw).symm)

theorem modelLog_of_band {H : ℂ → ℂ} {n : ℕ}
    (hj : 0 < J) (hD : ∀ x ∈ band J, DifferentiableAt ℂ D x)
    (hper : ∀ x ∈ band J, D (x + period) - D x = n * period)
    (he : ∀ w : ℂ, ‖w‖ ∈ Ioo J 1 → exp (D (log w)) = H w) :
    ModelLog H n J (fun w => D (log w) - n * log w) := by
  let E (x : ℂ) := D x - n * x
  have hE (x : ℂ) (hx : x ∈ band J) : DifferentiableAt ℂ E x :=
    (hD x hx).sub ((differentiableAt_id (𝕜 := ℂ) (x := x)).const_mul (n:ℂ))
  have hp (x : ℂ) (hx : x ∈ band J) : E (x + period) = E x := by
    unfold E
    rw [sub_eq_iff_eq_add.mp (hper x hx),mul_add]
    ring
  refine ⟨descend_holo hj hE hp,?_⟩
  intro w hw
  have hw₀ := norm_pos_iff.mp (hj.trans hw.1)
  rw [exp_sub,he w hw,Complex.exp_nat_mul,exp_log hw₀,mul_div_cancel₀ _ (pow_ne_zero _ hw₀)]

end Goldberg.Annular
