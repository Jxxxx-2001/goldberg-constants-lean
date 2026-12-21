import Goldberg.OuterLiftChart
import Goldberg.OuterLiftExtend
import Goldberg.OuterLiftIntegral

/-! The analytic continuation on each open angular gap dominates the polynomial
barrier. There are no assumptions on values at marked radii. -/
noncomputable section
namespace Goldberg.Outer
open UpperHalfPlane Set Real
set_option maxHeartbeats 1200000

def affine (t h : ℝ) (z : ℂ) := (log baseR : ℂ) + t * Complex.I + h*z

theorem affine_re (t h : ℝ) (z : ℂ) : (affine t h z).re = log baseR + h*z.re := by
  simp [affine,Complex.mul_re]

theorem affine_im (t h : ℝ) (z : ℂ) : (affine t h z).im = t + h*z.im := by
  simp [affine,Complex.mul_im]

theorem affine_circle (t h u : ℝ) :
    Complex.exp (affine t h (u * Complex.I)) = circleMap 0 baseR (t + h*u) := by
  rw [circleMap_zero,show affine t h (u * Complex.I) =
    (log baseR : ℂ) + ↑(t+h*u) * Complex.I by unfold affine; push_cast; ring,
    Complex.exp_add,←Complex.ofReal_exp,exp_log baseR_pos]

theorem affine_upper {t h : ℝ} (hh : 0 < h) (h₂ : h ≤ 2) {z : ℂ} (hz : z ∈ box) :
    (affine t h z).re < log 0.2 := by
  rw [affine_re]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hz.1).2 hh.le,baseR_span]

theorem affine_band {x y t h : ℝ} (hh : 0 < h) (h₂ : h ≤ 2) (hl : x < t-h)
    (hr : t+h < y) {z : ℂ} (hz : z ∈ box) : affine t h z ∈ band x y := by
  refine ⟨(affine_upper hh h₂ hz).trans (log_neg (by norm_num) (by norm_num)),?_⟩
  rw [affine_im]
  have hi := abs_le.mp hz.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hi.1 hh.le]
  · linarith [mul_le_mul_of_nonneg_left hi.2 hh.le]

theorem affine_radius {t h : ℝ} (hh : 0 < h) (h₂ : h ≤ 2) {z : ℂ} (hz : z ∈ box)
    (hp : 0 ≤ z.re) : ‖Complex.exp (affine t h z)‖ ∈ Icc baseR 0.2 := by
  rw [Complex.norm_exp,mem_Icc,←log_le_iff_le_exp baseR_pos,
    ← le_log_iff_exp_le (by norm_num)]
  refine ⟨?_,(affine_upper hh h₂ hz).le⟩
  rw [affine_re]
  exact le_add_of_nonneg_right (mul_nonneg hh.le hp)

theorem affine_strip {t h : ℝ} (hh : 0 < h) (h₂ : h ≤ 2) {z : ℂ} (hz : z ∈ box)
    (hp : 0 ≤ z.re) : affine t h z ∈ strip := by
  have ha := affine_radius (t:=t) hh h₂ hz hp
  exact ⟨lt_of_lt_of_le (by norm_num [baseR]) ha.1,ha.2.trans_lt (by norm_num)⟩

theorem Chart.bound {f L C : ℂ → ℂ} {hf : Exterior f} {H : C(strip,ℍ)} (hc : Chart hf L C H)
    (hd : DifferentiableOn ℂ f disk) {x y : ℝ} (hxy : Clear f x y)
    (t h : ℝ) (hh : 0 < h) (h₂ : h ≤ 2) (hl : x < t-h) (hr : t+h < y)
    (u : ℝ) (hu : |u| ≤ 1) :
    0.96*h*middle u ≤ height L (circleMap 0 baseR (t+h*u)) := by
  have hs {z : ℂ} (hz : z ∈ box) (hp : 0 ≤ z.re) :=
    affine_strip (t:=t) hh h₂ hz hp
  have hb {z : ℂ} (hz : z ∈ box) := affine_band hh h₂ hl hr hz
  have hz₀ : (0:ℂ) ∈ box := by simp [box]
  let w : strip := ⟨affine t h 0,hs hz₀ (by simp)⟩
  obtain ⟨U,hU,hp,he⟩ := extend hc.map hd hxy (w:=w) (hb hz₀)
  let W (z : ℂ) := C (U (affine t h z)) - (log (innerRadius 7) : ℂ)
  have hw (z : ℂ) (hz : z ∈ box) : DifferentiableAt ℂ W z := by
    have ha : DifferentiableAt ℂ (affine t h) z := by unfold affine; fun_prop
    exact (((hc.holo _ (hp _ (hb hz))).comp _ (hU _ (hb hz))).comp z ha).sub_const _
  have hw' {z : ℂ} (hz : z ∈ box) (hz' : 0 ≤ z.re) :
      (W z).re = height L (Complex.exp (affine t h z)) := by
    let v : strip := ⟨affine t h z,hs hz hz'⟩
    unfold W
    rw [Complex.sub_re,Complex.ofReal_re,he v (hb hz),hc.agree v]
  have hm (z : ℂ) (hz : z ∈ box) : 0.96*h * max z.re 0 ≤ (W z).re := by
    rcases le_total z.re 0 with hj|hj
    · unfold W
      rw [max_eq_right hj,mul_zero,Complex.sub_re,Complex.ofReal_re,sub_nonneg]
      exact (hc.positive _ (hp _ (hb hz))).le
    · rw [max_eq_left hj,hw' hz hj]
      apply le_trans _ (hc.lift.floor (affine_radius hh h₂ hz hj))
      rw [Complex.norm_exp,log_exp,affine_re]
      exact le_of_eq (by ring)
  have hu' : (u:ℂ) * Complex.I ∈ box := by simpa [box] using hu
  rw [← affine_circle,← hw' hu' (by simp)]
  exact square_bound (by positivity) hw hm hu

end Goldberg.Outer
