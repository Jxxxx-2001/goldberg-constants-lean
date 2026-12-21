import Goldberg.Geometry

/-!
# First variations in the penalized minimization argument

The marked points have velocities `-V`. The real derivative of the squared
pseudohyperbolic distance is written with explicit complex arithmetic.
-/

open scoped ComplexConjugate

noncomputable section

namespace Goldberg.Geometry

/-- Infinitesimal change of coordinates from the local surgery. -/
def V (p c : ℂ) (d : ℂ × ℂ) : ℂ :=
  d.1 - conj d.1 * p^2 + d.2 / (p-c) - conj d.2 * p^3 / (1 - conj c * p)

/-- Directional derivative of Δ² at (a,b) in the direction (x,y). -/
def dDeltaSq (a b x y : ℂ) : ℝ :=
  2 * (conj ((a-b)/(1-conj a*b)) *
    (((x-y)*(1-conj a*b)+(a-b)*(conj x*b+conj a*y))/(1-conj a*b)^2)).re

private theorem real_mul_re (t : ℝ) (z : ℂ) : ((t:ℂ) * z).re = t * z.re := by
  simp [Complex.mul_re]

private theorem V_add (p c : ℂ) (d e : ℂ × ℂ) : V p c (d+e) = V p c d + V p c e := by
  change V p c (d.1+e.1, d.2+e.2) = _
  simp only [V, map_add]
  ring

private theorem V_smul (p c : ℂ) (t : ℝ) (d : ℂ × ℂ) : V p c (t • d) = (t : ℂ) * V p c d := by
  change V p c (t • d.1, t • d.2) = _
  simp only [V, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem dDeltaSq_add (a b x y z t : ℂ) :
    dDeltaSq a b (x+z) (y+t) = dDeltaSq a b x y + dDeltaSq a b z t := by
  unfold dDeltaSq
  rw [← mul_add, ← Complex.add_re]
  congr 2
  rw [map_add]
  ring

theorem dDeltaSq_smul (a b x y : ℂ) (t : ℝ) :
    dDeltaSq a b ((t : ℂ)*x) ((t : ℂ)*y) = t * dDeltaSq a b x y := by
  unfold dDeltaSq
  rw [mul_left_comm t, ← real_mul_re t]
  congr 2
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- Normalized first variation of |p| minus the common penalty. -/
def velocity (a b p c : ℂ) (r : ℝ) : (ℂ × ℂ) →ₗ[ℝ] ℝ where
  toFun d := -(V p c d / p).re - ((1/25)/r) * dDeltaSq a b (-V a c d) (-V b c d)
  map_add' d e := by
    simp only [V_add, add_div, Complex.add_re, neg_add, dDeltaSq_add]
    ring
  map_smul' t d := by
    simp only [V_smul, ← mul_neg, dDeltaSq_smul, mul_div_assoc,
      real_mul_re, RingHom.id_apply, smul_eq_mul]
    ring

theorem velocity_apply (a b p c : ℂ) (r : ℝ) (d : ℂ × ℂ) :
    velocity a b p c r d =
      -(V p c d / p).re - ((1/25)/r) * dDeltaSq a b (-V a c d) (-V b c d) := rfl

variable {a b s c p : ℂ} {u v w r : ℝ}

private theorem small_mul (hr : r ≤ 0.0255) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖conj a*b‖ ≤ 0.001 := by
  rw [norm_mul, Complex.norm_conj]
  have hr0 := (norm_nonneg _).trans ha
  exact (mul_le_mul ha hb (norm_nonneg _) hr0).trans
    (by nlinarith [pow_le_pow_left₀ hr0 hr 2])

theorem denom_lower (hr : r ≤ 0.0255) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    0.999 ≤ ‖1 - conj a*b‖ := by
  have he := norm_sub_norm_le (1 : ℂ) (conj a*b)
  rw [norm_one] at he
  linarith [small_mul hr ha hb]

private theorem denom_upper (hr : r ≤ 0.0255) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖1 - conj a*b‖ ≤ 1.001 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [small_mul hr ha hb]

/-- Bounding the first variation without differentiating the norm at zero. -/
theorem dDeltaSq_bound (hr : r ≤ 0.0255) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (x y : ℂ) :
    |dDeltaSq a b x y| ≤ 2.02 * ‖a-b‖ * (‖x‖+‖y‖) := by
  have hl := denom_lower hr ha hb
  have hu := denom_upper hr ha hb
  have hd : ‖a-b‖ ≤ 0.051 := (norm_sub_le _ _).trans (by linarith)
  have ht : ‖conj x*b+conj a*y‖ ≤ 0.0255 * (‖x‖+‖y‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_add, mul_comm ‖x‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (hb.trans hr) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (ha.trans hr) (norm_nonneg _))
  have hn : ‖(x-y)*(1-conj a*b)+(a-b)*(conj x*b+conj a*y)‖ ≤
      1.003 * (‖x‖+‖y‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (norm_sub_le x y) hu (norm_nonneg _) (by positivity))
      (mul_le_mul hd ht (norm_nonneg _) (by norm_num))).trans ?_
    linarith [norm_nonneg x, norm_nonneg y]
  have hp : 0 < ‖1-conj a*b‖ := by linarith
  have hp3 : 0.997 ≤ ‖1-conj a*b‖^3 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 3)
  unfold dDeltaSq
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_div, norm_div, norm_pow, div_mul_div_comm,
    ← pow_succ', ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hnonneg : 0 ≤ ‖a-b‖ * (‖x‖+‖y‖) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hn (norm_nonneg (a-b)),
    mul_le_mul_of_nonneg_left hp3 hnonneg, hnonneg]


private theorem ratio_sum {x y D t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hxb : x ≤ 0.051) (hyb : y ≤ 0.051)
    (hxy : x-y < 34*(x*y)) (hyx : y-x < 34*(x*y))
    (hd : D ≤ x+y) (hd' : D ≤ 0.051) :
    D * ((t/x + 0.001*t) + (t/y + 0.001*t)) ≤ 5.12*t := by
  have hprod : 0 < x*y := by linarith
  have hx0 : 0 < x := lt_of_le_of_ne hx (by intro he; rw [← he, zero_mul] at hprod; exact lt_irrefl _ hprod)
  have hy0 : 0 < y := lt_of_le_of_ne hy (by intro he; rw [← he, mul_zero] at hprod; exact lt_irrefl _ hprod)
  have h1 : 0 ≤ 2.74*y-x := by linarith [mul_le_mul_of_nonneg_right hxb hy]
  have h2 : 0 ≤ 2.74*x-y := by linarith [mul_le_mul_of_nonneg_left hyb hx]
  have hq : (x+y)*(1/x+1/y) ≤ 5.11 := by
    field_simp
    linarith [mul_nonneg h1 h2]
  have h3 : D*(1/x+1/y) ≤ 5.11 :=
    (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq
  calc
    _ = (D*(1/x+1/y) + 0.002*D)*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht

private theorem V_phase_bound (hr : r ≤ 0.0255) (hc : ‖c‖ < r) (hp : ‖p‖ ≤ r) (A : ℂ) :
    ‖V p c (0,A)‖ ≤ ‖A‖/‖p-c‖ + 0.001*‖A‖ := by
  have hd := denom_lower hr hc.le hp
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hp.trans hr) 3
  simp only [V, map_zero, zero_mul, sub_zero, zero_add]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, Complex.norm_conj, norm_pow]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (by linarith : 0 < ‖1-conj c*p‖)]
  rw [mul_comm 0.001, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- The pole singularities cancel against the small distance between the zeros.
The estimate is uniform even when the zeros are very close. -/
theorem phase_penalty_bound (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖) (A : ℂ) :
    |dDeltaSq a b (-V a c (0,A)) (-V b c (0,A))| ≤ 10.4*‖A‖ := by
  have hca : ‖a-c‖ ≤ 0.051 := (norm_sub_le _ _).trans (by linarith)
  have hcb : ‖b-c‖ ≤ 0.051 := (norm_sub_le _ _).trans (by linarith)
  have hd : ‖a-b‖ ≤ 0.051 := (norm_sub_le _ _).trans (by linarith)
  have hd' : ‖a-b‖ ≤ ‖a-c‖ + ‖b-c‖ := by
    simpa using norm_sub_le (a-c) (b-c)
  rw [norm_mul, norm_sub_rev c a, norm_sub_rev c b] at hcrit
  have h1 : ‖a-c‖ - ‖b-c‖ < 34 * (‖a-c‖ * ‖b-c‖) := by
    have he := norm_sub_norm_le (c-a) (b-c)
    rw [norm_sub_rev c a, show c-a-(b-c) = 2*c-a-b by ring] at he
    exact he.trans_lt hcrit
  have h2 : ‖b-c‖ - ‖a-c‖ < 34 * (‖a-c‖ * ‖b-c‖) := by
    have he := norm_sub_norm_le (c-b) (a-c)
    rw [norm_sub_rev c b, show c-b-(a-c) = 2*c-a-b by ring] at he
    exact he.trans_lt hcrit
  have he := ratio_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg A) hca hcb h1 h2 hd' hd
  have hV := (mul_le_mul_of_nonneg_left
    (add_le_add (V_phase_bound hr hc ha A) (V_phase_bound hr hc hb A)) (norm_nonneg (a-b))).trans he
  refine (dDeltaSq_bound hr ha hb _ _).trans ?_
  rw [norm_neg, norm_neg, mul_assoc]
  linarith only [hV, norm_nonneg A]


/-- Infinitesimal disk automorphisms preserve Δ². -/
theorem beta_penalty_zero (a b c β : ℂ) :
    dDeltaSq a b (-V a c (β,0)) (-V b c (β,0)) = 0 := by
  let F := (a-b)/(1-conj a*b)
  have h :
      (((-V a c (β,0))-(-V b c (β,0)))*(1-conj a*b) +
        (a-b)*(conj (-V a c (β,0))*b+conj a*(-V b c (β,0))))/(1-conj a*b)^2 =
      F * (conj β*a - β*conj a) := by
    by_cases hd : 1-conj a*b = 0
    · simp [F, hd]
    simp only [V, map_zero, zero_mul, zero_div, add_zero, sub_zero,
      map_neg, map_sub, map_mul, map_pow, starRingEnd_self_apply]
    unfold F
    have hne : 1-conj a*b ≠ 0 := hd
    rw [div_eq_iff (pow_ne_zero 2 hne), mul_right_comm _ (conj β*a - β*conj a),
      sq (1-conj a*b), ← mul_assoc _ (1-conj a*b), div_mul_cancel₀ _ hne]
    ring
  have ht : (conj β*a - β*conj a).re = 0 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold dDeltaSq
  rw [h, ← mul_assoc, mul_comm (conj _), Complex.mul_conj, real_mul_re, ht,
    mul_zero, mul_zero]

private theorem beta_radial (hc : ‖c‖ < r) (hp : ‖p‖ = r) (β : ℂ) :
    (V p c (β,0) / p).re = (1/r^2-1) * (conj β*p).re := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith [norm_nonneg c])
  have h : V p c (β,0) / p = β/p - conj β*p := by
    simp only [V, map_zero, zero_mul, zero_div, add_zero, sub_zero]
    field_simp
  rw [h, Complex.sub_re, Complex.div_re, Complex.normSq_eq_norm_sq, hp,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- With vanishing weights inactive marks need no regularity condition. -/
private theorem weighted_beta_radial (hc : ‖c‖ < r) (hu : 0 ≤ u)
    (hp : 0 < u → ‖p‖ = r) (β : ℂ) :
    u * (V p c (β,0) / p).re = (1/r^2-1) * (conj β*((u:ℂ)*p)).re := by
  rcases hu.eq_or_lt with he | he
  · simp [← he]
  rw [beta_radial hc (hp he), mul_left_comm (conj β), real_mul_re]
  ring

private theorem weighted_velocity
    (hsum : u+v+w=1)
    (hvel : ∀ d : ℂ × ℂ, u * velocity a b a c r d + v * velocity a b b c r d +
      w * velocity a b s c r d = 0) (d : ℂ × ℂ) :
    u * (V a c d / a).re + v * (V b c d / b).re + w * (V s c d / s).re =
      -(((1/25)/r) * dDeltaSq a b (-V a c d) (-V b c d)) := by
  specialize hvel d
  simp only [velocity_apply] at hvel
  linarith only [hvel, congrArg
    (fun x : ℝ => x * (((1/25)/r)*dDeltaSq a b (-V a c d) (-V b c d))) hsum]

/-- The automorphism directions give the first moment for the very same weights. -/
theorem velocity_balance (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u+v+w=1)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r) (hs : 0 < w → ‖s‖ = r)
    (hvel : ∀ d : ℂ × ℂ, u * velocity a b a c r d + v * velocity a b b c r d +
      w * velocity a b s c r d = 0) :
    (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0 := by
  let M := (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s
  have he := weighted_velocity hsum hvel (M,0)
  rw [beta_penalty_zero, mul_zero, neg_zero,
    weighted_beta_radial hc hu ha, weighted_beta_radial hc hv hb, weighted_beta_radial hc hw hs,
    ← mul_add, ← mul_add, ← Complex.add_re, ← Complex.add_re, ← mul_add, ← mul_add] at he
  change (1/r^2-1) * (conj M * M).re = 0 at he
  rw [mul_comm (conj M), Complex.mul_conj, Complex.ofReal_re] at he
  have hr0 := (norm_nonneg _).trans_lt hc
  have ht : 0 < 1/r^2-1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity : 0 < r^2)]
    linarith [pow_le_pow_left₀ hr0.le hr 2]
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht.ne')


private theorem phase_radial (hc : ‖c‖ < r) (hp : ‖p‖ = r) (A : ℂ) :
    (V p c (0,A) / p).re = (A * pole p c).re := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith [norm_nonneg c])
  have h : V p c (0,A) / p =
      A * (1/(p*(p-c))) - conj (A * ((conj p)^2 / (1-conj p*c))) := by
    simp only [V, map_zero, zero_mul, zero_sub, neg_zero, zero_add, map_mul, map_div₀,
      map_pow, map_sub, map_one, starRingEnd_self_apply]
    rw [mul_comm p (conj c)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show p^3 = p^2*p by ring]
    calc
      _ = A * (p-c)⁻¹ * p⁻¹ -
          conj A * p^2 * (1-conj c*p)⁻¹ * (p*p⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp0]; ring
  rw [h, Complex.sub_re, Complex.conj_re, pole, mul_sub A, Complex.sub_re]

private theorem weighted_phase_radial (hc : ‖c‖ < r) (hu : 0 ≤ u)
    (hp : 0 < u → ‖p‖ = r) (A : ℂ) :
    u * (V p c (0,A) / p).re = (A*((u:ℂ)*pole p c)).re := by
  rcases hu.eq_or_lt with he | he
  · simp [← he]
  rw [phase_radial hc (hp he), mul_left_comm A, real_mul_re]

/-- Choose exactly the conjugate phase, avoiding any normalization when Q = 0. -/
theorem velocity_Q (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (ha' : ‖a‖ ≤ r) (hb' : ‖b‖ ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u+v+w=1)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r) (hs : 0 < w → ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hvel : ∀ d : ℂ × ℂ, u * velocity a b a c r d + v * velocity a b b c r d +
      w * velocity a b s c r d = 0) :
    ‖Q a b s c u v w‖ ≤ (1 / 25) * 10.4 / r := by
  let q := Q a b s c u v w
  have hr0 := (norm_nonneg _).trans_lt hc
  have he := weighted_velocity hsum hvel (0,conj q)
  rw [weighted_phase_radial hc hu ha, weighted_phase_radial hc hv hb, weighted_phase_radial hc hw hs,
    ← Complex.add_re, ← Complex.add_re, ← mul_add, ← mul_add] at he
  change (conj q * q).re = _ at he
  rw [mul_comm (conj q), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at he
  have hpen := phase_penalty_bound hr hc ha' hb' hcrit (conj q)
  rw [Complex.norm_conj] at hpen
  change ‖q‖ ≤ _
  rcases (norm_nonneg q).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [← sq, he, ← mul_neg, show (1 / 25) * 10.4 / r * ‖q‖ =
    ((1 / 25)/r) * (10.4*‖q‖) by ring]
  exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hpen) (by positivity)

/-- All supported, nonnegative, normalized common weights lead to a contradiction. -/
theorem impossible_velocity (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (ha' : ‖a‖ ≤ r) (hb' : ‖b‖ ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u+v+w=1)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r) (hs : 0 < w → ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hvel : ∀ d : ℂ × ℂ, u * velocity a b a c r d + v * velocity a b b c r d +
      w * velocity a b s c r d = 0) : False :=
  impossible hr hc hu hv hw hsum (velocity_balance hr hc hu hv hw hsum ha hb hs hvel)
    ha hb hs hcrit (velocity_Q hr hc ha' hb' hu hv hw hsum ha hb hs hcrit hvel)

end Goldberg.Geometry

end
