import Goldberg.DerivativeBounds.NodeMajorant
import Goldberg.DerivativeBounds.NodeIntegrate
import Goldberg.DerivativeBounds.NodeMeanConstants
import Goldberg.DerivativeBounds.ModeSumMean

/-! Circle means. A quadratic lower bound for cosh reduces the inner
integral to the ordinary arctangent integral, uniformly on both bands. -/
noncomputable section
namespace Goldberg.Node
open Real Annular Set
open Complex (I)

variable {p : ℕ} {D : ℂ → ℂ} {r b c : ℝ}

theorem radius_lt (hp : p = 2 ∨ p = 3) : innerRadius (K p) < 0.7 := by
  rcases hp with rfl|rfl
  · rw [K₂]
    nlinarith [Band.sigma_three.1,Band.sigma_three.2,
      Real.sq_sqrt (show 0 ≤ innerRadius 3 from (Real.exp_pos _).le)]
  · rw [K₃]
    nlinarith [Band.sigma_five.1,Band.sigma_five.2,
      Real.sq_sqrt (show 0 ≤ innerRadius 5 from (Real.exp_pos _).le)]

theorem ramp_apply (hp : 1 < p) (hs : 0 < sin (gamma p))
    (hr : r ∈ Ioo (innerRadius (K p)) 1) (hc : 0 ≤ c)
    (hD : HolAnn (innerRadius (K p)) D)
    (ht : ∀ t, ‖D (circleMap 0 r t)‖ ≤ ramp p (sin (gamma p)) b c t) :
    circleMean D r ≤ 7/5 * (c * (π*d p/sin (gamma p)) +
      (2*d p + arcosh (K p)*b)/(d p*sin (gamma p)^2)) := by
  have h0 : 0 < r := (show 0 < innerRadius (K p) from Real.exp_pos _).trans hr.1
  have hd : Continuous (fun t => ‖D (circleMap 0 r t)‖) := by
    apply Continuous.norm
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hh : ‖circleMap 0 r t‖ ∈ Ioo (innerRadius (K p)) 1 := by
      rwa [mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 h0.le t)]
    exact (hD _ hh).continuousAt.comp (continuous_circleMap _ _).continuousAt
  rw [mean_integral]
  apply le_trans _ (ramp_bound hp hs hc)
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
    (by linarith [pi_pos]) (hd.intervalIntegrable _ _)
    ((ramp_cont hp hs).intervalIntegrable _ _) (fun t _ => ht t)) (by positivity)

theorem Controlled.on_circle (h : Controlled p D) (hp : 1 < p)
    (hs : 0 < sin (gamma p)) (hr : r ∈ Ioo (innerRadius (K p)) 1) (t : ℝ)
    (hm : let x := (Real.log r : ℂ) + t * I
          ‖multiplier p x‖ = arcosh (K p) * (τ p x).im / sin (gamma p)) :
    let y := (τ p ((Real.log r : ℂ) + t * I)).im
    0 < y ∧ ‖D (circleMap 0 r t)‖ ≤ 7/5 * (arcosh (K p) / sin (gamma p)) * max y (1/y) := by
  have h0 : 0 < r := (show 0 < innerRadius (K p) from Real.exp_pos _).trans hr.1
  let x := (Real.log r : ℂ) + t * I
  have he : Complex.exp x = circleMap 0 r t := by
    rw [circleMap_zero,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log h0]
  have hx : x ∈ band (innerRadius (K p)) := by
    change ‖Complex.exp x‖ ∈ Ioo _ _
    rwa [he,mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 h0.le t)]
  have hy := τ_im hp hx
  refine ⟨hy,?_⟩
  rw [← he]
  apply le_trans (h x hx)
  change ‖multiplier p x‖ = _ at hm
  rw [hm]
  apply le_of_eq
  dsimp only [x] at *
  field_simp

theorem Controlled.inner (h : Controlled p D) (hp : p = 2 ∨ p = 3)
    (hD : HolAnn (innerRadius (K p)) D) :
    circleMean D (innerRadius (K p)/0.7) ≤ 7/5 * (π * d p / sin (gamma p) +
      (2*d p - arcosh (K p)*cos (gamma p)) / (d p * sin (gamma p)^2)) := by
  have hr := radius_lt hp
  have h0 : 0 < innerRadius (K p) := Real.exp_pos _
  have hu : innerRadius (K p)/0.7 ∈ Ioo (innerRadius (K p)) 1 :=
    ⟨by rw [lt_div_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith,
     by rw [div_lt_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith⟩
  have hl : 1 < p := by omega
  have hs := sin_gamma hp
  have hq := arcosh_pos (K_gt hl)
  suffices tt : ∀ t, ‖D (circleMap 0 (innerRadius (K p)/0.7) t)‖ ≤
      ramp p (sin (gamma p)) (-cos (gamma p)) 1 t by
    simpa only [one_mul,mul_neg,← sub_eq_add_neg] using ramp_apply hl hs hu zero_le_one hD tt
  intro t
  obtain ⟨he,hm⟩ := mean_inner hl hs t
  obtain ⟨hy,ht⟩ := h.on_circle hl hs hu t hm
  refine ht.trans ?_
  rw [ramp,one_mul,← sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := inner_y_le (x := slope p t) hs (d_pos hl)
  rw [he] at hy ⊢
  rw [one_div,inv_div]
  exact max_le (le_add_of_nonneg_of_le (one_div_pos.mpr hy |>.le |>.trans_eq
    (by rw [one_div,inv_div])) h1)
    (le_add_of_nonneg_right (hy.le.trans h1))

theorem Controlled.outer (h : Controlled 3 D) (hD : HolAnn (innerRadius (K 3)) D) :
    circleMean D 0.7 ≤ 66 := by
  have hp : (3:ℕ) = 2 ∨ (3:ℕ) = 3 := Or.inr rfl
  have hl : 1 < (3:ℕ) := by decide
  have hs := sin_gamma hp
  have hc := cos_gamma hp
  have hq := arcosh_pos (K_gt hl)
  have hu : (0.7:ℝ) ∈ Ioo (innerRadius (K 3)) 1 := ⟨radius_lt hp,by norm_num⟩
  apply le_trans _ outer_three
  suffices tt : ∀ t, ‖D (circleMap 0 0.7 t)‖ ≤ ramp 3 (sin (gamma 3)) (cos (gamma 3)) 0 t by
    simpa only [zero_mul,zero_add] using ramp_apply hl hs hu le_rfl hD tt
  intro t
  obtain ⟨he,hm⟩ := mean_outer hl hs t
  obtain ⟨hy,ht⟩ := h.on_circle hl hs hu t hm
  refine ht.trans ?_
  rw [ramp,zero_mul,add_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [he] at hy ⊢
  have ha : d 3 * sin (gamma 3) / (cosh (slope 3 t) + cos (gamma 3)) ≤ 1 := by
    rw [div_le_iff₀ (add_pos (cosh_pos _) hc)]
    linarith [gamma_small,cosh_pos (slope 3 t)]
  rw [max_eq_right (ha.trans ((one_le_div hy).mpr ha)),one_div,inv_div]

end Goldberg.Node
