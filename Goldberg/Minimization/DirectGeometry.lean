import Goldberg.Variation.Geometry

/-! Section 7.3. The exact moment equations on the active circle. -/
noncomputable section
namespace Goldberg.Direct
open Geometry
open scoped ComplexConjugate

private def direct (p c : ℂ) : ℂ := 1 / (p * (p - c))

variable {a b s c p : ℂ} {u v w r : ℝ}

private theorem radius_pos (hc : ‖c‖ < r) : 0 < r :=
  lt_of_le_of_lt (norm_nonneg _) hc

private theorem mark_ne (hc : ‖c‖ < r) (hp : ‖p‖ = r) : p ≠ 0 :=
  norm_pos_iff.mp (hp.symm ▸ radius_pos hc : 0 < ‖p‖)

private theorem diff_ne (hc : ‖c‖ < r) (hp : ‖p‖ = r) : p - c ≠ 0 :=
  sub_ne_zero.mpr fun he => by rw [he] at hp; exact hc.ne hp

private theorem denominator (hc : ‖c‖ < r) (hp : ‖p‖ = r) :
    1 - r^2 ≤ ‖1 - conj p * c‖ := by
  have hd := norm_sub_norm_le (1 : ℂ) (conj p * c)
  rw [norm_one, norm_mul, Complex.norm_conj, hp] at hd
  have h : r * ‖c‖ ≤ r^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hc.le (radius_pos hc).le
  linarith

private theorem denom_pos (hr : r ≤ 0.0255) (hr0 : 0 < r) : 0 < 1 - r^2 := by
  linarith [pow_le_pow_left₀ hr0.le hr 2]

/-- Evaluate the second moment for equal masses at p and -p, clearing
the denominators in the displayed antipodal identity. -/
theorem antipodal (hr : r ≤ 0.0255) (hc : ‖c‖ < r) (hp : ‖p‖ = r) :
    (pole p c + pole (-p) c) * ((p^2-c^2)*(1-(conj p)^2*c^2)) =
      2 * (1-(r:ℂ)^4) := by
  have hm : ‖-p‖ = r := by rwa [norm_neg]
  have h0 := mark_ne hc hp
  have h1 := diff_ne hc hp
  have h2 := diff_ne hc hm
  have h3 := norm_pos_iff.mp ((denom_pos hr (radius_pos hc)).trans_le (denominator hc hp))
  have h4 := norm_pos_iff.mp ((denom_pos hr (radius_pos hc)).trans_le (denominator hc hm))
  rw [map_neg, neg_mul, sub_neg_eq_add] at h4
  have he : p * conj p = (r:ℂ)^2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp, Complex.ofReal_pow]
  calc
    _ = 2 * (1 - (p * conj p)^2) := by
      unfold pole
      rw [map_neg, neg_mul (conj p) c, sub_neg_eq_add]
      have hd : (1 / (p*(p-c)) + 1 / (-p*(-p-c))) * (p^2-c^2) = 2 := by
        field_simp
        ring
      have hf : ((conj p)^2 / (1-conj p*c) + (-conj p)^2 / (1+conj p*c)) *
          (1-(conj p)^2*c^2) = 2*(conj p)^2 := by
        rw [show 1-(conj p)^2*c^2 = (1-conj p*c)*(1+conj p*c) by ring,
          add_mul, ← mul_assoc, div_mul_cancel₀ _ h3,
          mul_comm (1-conj p*c), ← mul_assoc, div_mul_cancel₀ _ h4]
        ring
      rw [show ∀ x y z t : ℂ, x-y+(z-t) = (x+z)-(y+t) by intros; ring,
        sub_mul, ← mul_assoc, hd, mul_comm (p^2-c^2), ← mul_assoc, hf]
      ring
    _ = _ := by rw [he]; ring

/-- This also handles a single supported mark. -/
theorem short_support (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r)
    (hbal : (u:ℂ)*a + (v:ℂ)*b = 0)
    (hQ : (u:ℂ)*pole a c + (v:ℂ)*pole b c = 0) : False := by
  rcases hu.eq_or_lt with hu0 | hu0
  · have hv1 : v = 1 := by linarith
    exact mark_ne hc (hb (by linarith)) (by simpa [← hu0, hv1] using hbal)
  rcases hv.eq_or_lt with hv0 | hv0
  · have hu1 : u = 1 := by linarith
    exact mark_ne hc (ha hu0) (by simpa [← hv0, hu1] using hbal)
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left hbal)
  rw [norm_neg,norm_mul,norm_mul,Complex.norm_of_nonneg hu,Complex.norm_of_nonneg hv,
      ha hu0,hb hv0] at hn
  have huv := mul_right_cancel₀ (radius_pos hc).ne' hn
  subst v
  have un : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  rw [← mul_add] at hbal hQ
  have hb' := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hbal).resolve_left un)
  have he := antipodal hr hc (ha hu0)
  rw [← hb', (mul_eq_zero.mp hQ).resolve_left un, zero_mul] at he
  have hh : (0:ℝ) = 2*(1-r^4) := by exact_mod_cast he
  linarith [pow_le_pow_left₀ (radius_pos hc).le hr 4]

/-- Clearing the cubic directly also covers the critical point c = 0. -/
private theorem three_numerator
    (hc : ‖c‖ < r) (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hsum : u + v + w = 1) (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0) :
    ((u : ℂ)*direct a c + (v : ℂ)*direct b c + (w : ℂ)*direct s c) *
      ((a-c)*(b-c)*(s-c)) = c - (a+b+s) := by
  have hi := inverse_balance hc hbal ha hb hs
  have ht : (u : ℂ) + (v : ℂ) + (w : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, hsum, Complex.ofReal_one]
  let K := a*b + a*s + b*s - c*(a+b+s) + c^2
  calc
    _ = ((u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s) +
        (c-(a+b+s))*((u : ℂ)+(v : ℂ)+(w : ℂ)) +
        K*((u : ℂ)/a + (v : ℂ)/b + (w : ℂ)/s) := by
      have ha0 := mark_ne hc ha
      have hb0 := mark_ne hc hb
      have hs0 := mark_ne hc hs
      have hac := diff_ne hc ha
      have hbc := diff_ne hc hb
      have hsc := diff_ne hc hs
      unfold direct K
      field_simp
      ring
    _ = _ := by rw [hbal, ht, hi, mul_zero, mul_one, zero_add, add_zero]

/-- Sharp reflection estimate from the exact pole equation. -/
theorem error_bound (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u+v+w=1)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hbal : (u:ℂ)*a + (v:ℂ)*b + (w:ℂ)*s = 0)
    (hQ : Q a b s c u v w = 0) :
    ‖c - (a+b+s)‖ ≤ 2*r^3/(1-r^2) * ‖(c-a)*(c-b)‖ := by
  let refl := fun p : ℂ => (conj p)^2 / (1 - conj p * c)
  let R := r^2/(1-r^2)
  have h0 := radius_pos hc
  have hd := denom_pos hr h0
  have ht {t : ℝ} {p : ℂ} (ht0 : 0 ≤ t) (hp : ‖p‖ = r) : ‖(t:ℂ) * refl p‖ ≤ t * R := by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    apply mul_le_mul_of_nonneg_left _ ht0
    unfold refl R
    rw [norm_div, norm_pow, Complex.norm_conj, hp]
    exact div_le_div_of_nonneg_left (sq_nonneg r) hd (denominator hc hp)
  have he : ‖(u:ℂ)*refl a + (v:ℂ)*refl b + (w:ℂ)*refl s‖ ≤ R := by
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (ht hu ha) (ht hv hb))) (ht hw hs)) ?_)
    rw [← add_mul, ← add_mul, hsum, one_mul]
  have hi : (u:ℂ)*direct a c + (v:ℂ)*direct b c + (w:ℂ)*direct s c =
      Q a b s c u v w + ((u:ℂ)*refl a + (v:ℂ)*refl b + (w:ℂ)*refl s) := by
    unfold Q pole direct refl
    ring
  have hsc : ‖s-c‖ ≤ 2*r := (norm_sub_le _ _).trans (by linarith)
  rw [← three_numerator hc ha hb hs hsum hbal, hi, hQ, zero_add, norm_mul,
    norm_mul ((a-c)*(b-c)), show (a-c)*(b-c) = (c-a)*(c-b) by ring]
  refine (mul_le_mul he (mul_le_mul_of_nonneg_left hsc (norm_nonneg _))
    (by positivity) (show 0 ≤ R by unfold R; positivity)).trans ?_
  unfold R
  exact le_of_eq (by ring)

/-- The numerical coefficient of the last line in Section 7.3. -/
theorem coefficient (hr : r ≤ 0.0255) (hr0 : 0 < r) :
    34*r + 8*r^4/(1-r^2) < 0.868 := by
  have h2 := pow_le_pow_left₀ hr0.le hr 2
  have h4 := pow_le_pow_left₀ hr0.le hr 4
  have h : 8*r^4/(1-r^2) ≤ 8*(0.0255:ℝ)^4/(1-0.0255^2) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  linarith

theorem obstruction (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hE : ‖c - (a+b+s)‖ ≤ 2*r^3/(1-r^2) * ‖(c-a)*(c-b)‖) : False := by
  let B := ‖(c-a)*(c-b)‖
  let E := c - (a+b+s)
  have hr0 := radius_pos hc
  have hB : 0 < B := by unfold B; linarith [norm_nonneg (2*c-a-b)]
  have h1 : ‖2*s+a+b‖ ≤ 34 * B + 2*‖E‖ := by
    rw [show 2*s+a+b = (2*c-a-b)-2*E by unfold E; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_two]
    exact add_le_add hcrit.le le_rfl
  have h2 : ‖c+s‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have h3 : B < B := by
    calc
      _ = ‖(s+a)*(s+b) + E*(c+s)‖ := by unfold B E; congr 1; ring
      _ ≤ ‖(s+a)*(s+b)‖ + ‖E*(c+s)‖ := norm_add_le _ _
      _ ≤ r * (34*B + 2*‖E‖) + ‖E‖*(2*r) := by
        rw [norm_mul E]
        exact add_le_add ((circle_product_le hr0 ha hb hs).trans
          (mul_le_mul_of_nonneg_left h1 hr0.le)) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = 34*r*B + 4*r*‖E‖ := by ring
      _ ≤ 34*r*B + 4*r*(2*r^3/(1-r^2)*B) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))
      _ = (34*r + 8*r^4/(1-r^2))*B := by ring
      _ < 0.868*B := mul_lt_mul_of_pos_right (coefficient hr hr0) hB
      _ < B := by linarith
  exact lt_irrefl _ h3

theorem impossible (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r) (hs : 0 < w → ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hQ : Q a b s c u v w = 0) : False := by
  rcases hu.eq_or_lt with hu0 | hu0
  · subst u
    exact short_support hr hc hv hw (by simpa using hsum) hb hs (by simpa using hbal)
      (by simpa [Q] using hQ)
  rcases hv.eq_or_lt with hv0 | hv0
  · subst v
    exact short_support hr hc hu hw (by simpa using hsum) ha hs (by simpa using hbal)
      (by simpa [Q] using hQ)
  rcases hw.eq_or_lt with hw0 | hw0
  · subst w
    exact short_support hr hc hu hv (by simpa using hsum) ha hb (by simpa using hbal)
      (by simpa [Q] using hQ)
  exact obstruction hr hc (ha hu0) (hb hv0) (hs hw0) hcrit
    (error_bound hr hc hu hv hw hsum (ha hu0) (hb hv0) (hs hw0) hbal hQ)

end Goldberg.Direct
