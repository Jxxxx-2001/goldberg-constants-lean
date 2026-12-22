import Goldberg.DerivativeBounds.NodeCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact integration of the two summands in the real majorant. -/
noncomputable section
namespace Goldberg.Node
open Real Annular

def ramp (p : ℕ) (s b c t : ℝ) :=
  (7/5) * (arcosh (K p) / s) *
    ((cosh (slope p t) + b) / (d p * s) + c * (2*d p*s/(s^2+(slope p t)^2)))

theorem ramp_cont {p : ℕ} {s b c : ℝ} (hp : 1 < p) (hs : 0 < s) :
    Continuous (ramp p s b c) := by
  have hd := d_pos hp
  unfold ramp slope
  fun_prop (disch := intros; positivity)

private def rampPrim (p : ℕ) (s b c t : ℝ) :=
  (7/5)*(π/s)*((sinh (slope p t)+slope p t*b)/(d p*s)+c*2*d p*arctan (slope p t/s))

private theorem ramp_deriv {p : ℕ} {s b c : ℝ} (hp : 1 < p) (hs : 0 < s) (t : ℝ) :
    HasDerivAt (rampPrim p s b c) (ramp p s b c t) t := by
  have h : HasDerivAt (slope p) (arcosh (K p)/π) t := by
    have h₀ := (hasDerivAt_id' t).const_mul (arcosh (K p)/π)
    rw [mul_one] at h₀
    exact h₀
  have hd := (((h.sinh.add (h.mul_const b)).div_const (d p*s)).add
    ((h.div_const s).arctan.const_mul (c*2*d p))).const_mul ((7/5)*(π/s))
  have hd' := d_pos hp
  have hπ := pi_pos
  convert hd using 1
  · rfl
  unfold ramp
  field_simp

private theorem sinh_endpoint {p : ℕ} (hp : 1 < p) :
    sinh (arcosh (K p)) = 2*d p := by
  rw [sinh_arcosh (K_gt hp).le]
  have hd := d_pos hp
  rw [show (K p)^2-1 = (2*d p)^2 by rw [mul_pow,d_sq hp,K]; ring,
    Real.sqrt_sq (by positivity)]

theorem ramp_average {p : ℕ} {s b c : ℝ} (hp : 1 < p) (hs : 0 < s) :
    (1 / (2*π)) * (∫ t in -π..π, ramp p s b c t) =
      7/5 * (c * (2 * arctan (arcosh (K p)/s) * d p/s) +
        (2*d p + arcosh (K p)*b)/(d p*s^2)) := by
  have hd := d_pos hp
  have hπ := pi_pos
  have ht : slope p π = arcosh (K p) := div_mul_cancel₀ _ hπ.ne'
  have ht' : slope p (-π) = -arcosh (K p) := by unfold slope; rw [mul_neg,div_mul_cancel₀ _ hπ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := rampPrim p s b c)
      (fun t _ => ramp_deriv hp hs t) ((ramp_cont hp hs).intervalIntegrable _ _),
    rampPrim,rampPrim,ht,ht',sinh_neg,neg_div,arctan_neg,sinh_endpoint hp]
  field_simp
  ring

theorem ramp_bound {p : ℕ} {s b c : ℝ} (hp : 1 < p) (hs : 0 < s) (hc : 0 ≤ c) :
    (1 / (2*π)) * (∫ t in -π..π, ramp p s b c t) ≤
       7/5 * (c * (π*d p/s) + (2*d p + arcosh (K p)*b)/(d p*s^2)) := by
  rw [ramp_average hp hs]
  have hd := d_pos hp
  have ha : 2 * arctan (arcosh (K p)/s) ≤ π := by
    linarith [arctan_lt_pi_div_two (arcosh (K p)/s)]
  gcongr

end Goldberg.Node
