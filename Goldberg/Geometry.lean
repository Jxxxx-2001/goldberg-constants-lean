import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

noncomputable section

namespace Goldberg.Geometry

/-- The coefficient of the complex phase at an active mark. -/
def pole (p c : ℂ) : ℂ := 1 / (p * (p - c)) - (conj p)^2 / (1 - conj p * c)

/-- The same weights as in the first moment condition must occur here. -/
def Q (a b s c : ℂ) (u v w : ℝ) : ℂ :=
  (u : ℂ) * pole a c + (v : ℂ) * pole b c + (w : ℂ) * pole s c

private def direct (p c : ℂ) : ℂ := 1 / (p * (p - c))

variable {a b s c p : ℂ} {u v w r : ℝ}

private theorem radius_pos (hc : ‖c‖ < r) : 0 < r :=
  lt_of_le_of_lt (norm_nonneg _) hc

private theorem mark_ne (hc : ‖c‖ < r) (hp : ‖p‖ = r) : p ≠ 0 :=
  norm_pos_iff.mp (hp.symm ▸ radius_pos hc : 0 < ‖p‖)

private theorem diff_ne (hc : ‖c‖ < r) (hp : ‖p‖ = r) : p - c ≠ 0 :=
  sub_ne_zero.mpr fun he => by rw [he] at hp; exact hc.ne hp

private theorem diff_bound (hc : ‖c‖ < r) (hp : ‖p‖ = r) : ‖p - c‖ ≤ 2 * r := by
  exact (norm_sub_le p c).trans (by linarith)

/-- The reflected pole has norm at most one throughout the small disk.
This coarse estimate is enough for the final strict contradiction. -/
theorem reflection_le (hr : r ≤ 0.0255) (hc : ‖c‖ < r) (hp : ‖p‖ = r) :
    ‖(conj p)^2 / (1 - conj p * c)‖ ≤ 1 := by
  have hr0 := radius_pos hc
  have hr2 := pow_le_pow_left₀ hr0.le hr 2
  have hd := norm_sub_norm_le (1 : ℂ) (conj p * c)
  rw [norm_one, norm_mul, Complex.norm_conj, hp] at hd
  have hh : r * ‖c‖ ≤ r ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hc.le hr0.le
  have hd0 : 0 < ‖1 - conj p * c‖ := by linarith
  rw [norm_div, norm_pow, Complex.norm_conj, hp, div_le_iff₀ hd0]
  linarith

private theorem direct_bound
    (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hQ : ‖Q a b s c u v w‖ ≤ (1 / 25) * 10.4 / r) :
    ‖(u : ℂ) * direct a c + (v : ℂ) * direct b c + (w : ℂ) * direct s c‖ * (2*r) ≤ 1 := by
  let refl := fun p : ℂ => (conj p)^2 / (1 - conj p * c)
  have ht {t : ℝ} {p : ℂ} (ht0 : 0 ≤ t) (hp : ‖p‖ = r) : ‖(t : ℂ) * refl p‖ ≤ t := by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact mul_le_of_le_one_right ht0 (reflection_le hr hc hp)
  have he : ‖(u : ℂ) * refl a + (v : ℂ) * refl b + (w : ℂ) * refl s‖ ≤ 1 := by
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (ht hu ha) (ht hv hb))) (ht hw hs)) hsum.le)
  have hi : (u : ℂ) * direct a c + (v : ℂ) * direct b c + (w : ℂ) * direct s c =
      Q a b s c u v w + ((u : ℂ) * refl a + (v : ℂ) * refl b + (w : ℂ) * refl s) := by
    unfold Q pole direct refl
    ring
  have hr0 := radius_pos hc
  rw [hi]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hQ he))
    (show 0 ≤ 2*r by positivity)).trans ?_
  rw [add_mul, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hr0.ne']
  linarith


private theorem weighted_inv (hc : ‖c‖ < r) (hp : ‖p‖ = r) (t : ℝ) :
    (t : ℂ) / p = conj ((t : ℂ)*p) / ((r : ℂ)^2) := by
  rw [map_mul, Complex.conj_ofReal, ← hp, ← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hn := mark_ne hc hp
  have hn' : conj p ≠ 0 := by simpa using hn
  field_simp

/-- Balance implies the inverse moment vanishes on a circle. -/
theorem inverse_balance (hc : ‖c‖ < r)
    (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r) :
    (u : ℂ) / a + (v : ℂ) / b + (w : ℂ) / s = 0 := by
  rw [weighted_inv hc ha, weighted_inv hc hb, weighted_inv hc hs,
    ← add_div, ← add_div, ← map_add, ← map_add, hbal, map_zero, zero_div]

private theorem two_numerator
    (hc : ‖c‖ < r) (ha : ‖a‖ = r) (hb : ‖b‖ = r)
    (hsum : u + v = 1) (hbal : (u : ℂ)*a + (v : ℂ)*b = 0) :
    ((u : ℂ)*direct a c + (v : ℂ)*direct b c) * ((a-c)*(b-c)) = -1 := by
  have hi : (u : ℂ)/a + (v : ℂ)/b = 0 := by
    rw [weighted_inv hc ha, weighted_inv hc hb, ← add_div, ← map_add,
      hbal, map_zero, zero_div]
  have ht : (u : ℂ) + (v : ℂ) = 1 := by rw [← Complex.ofReal_add, hsum, Complex.ofReal_one]
  calc
    _ = (a+b-c) * ((u : ℂ)/a + (v : ℂ)/b) - ((u : ℂ)+(v : ℂ)) := by
      have ha0 := mark_ne hc ha
      have hb0 := mark_ne hc hb
      have hac := diff_ne hc ha
      have hbc := diff_ne hc hb
      unfold direct
      field_simp
      ring
    _ = -1 := by rw [hi, ht, mul_zero, zero_sub]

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


/-- The two halves of twice the product have equal norm by conjugation.
No division by s+a or s+b is needed, including for antipodal marks. -/
theorem circle_product_le (hr0 : 0 < r) (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r) :
    ‖(s+a)*(s+b)‖ ≤ r * ‖2*s+a+b‖ := by
  have hi : s*a*b*conj (2*s+a+b) = (r : ℂ)^2 * (s*(a+b)+2*a*b) := by
    rw [map_add, map_add, map_mul, map_ofNat]
    calc
      _ = 2*a*b*(s*conj s) + s*b*(a*conj a) + s*a*(b*conj b) := by ring
      _ = _ := by
        simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, hb, hs, Complex.ofReal_pow]
        ring
  have he : ‖s*(a+b)+2*a*b‖ = r * ‖2*s+a+b‖ := by
    have hn := congrArg norm hi
    simp only [norm_mul, norm_pow, Complex.norm_conj, ha, hb, hs, Complex.norm_of_nonneg hr0.le] at hn
    apply mul_left_cancel₀ (pow_ne_zero 2 hr0.ne')
    rw [← hn]
    ring
  have hd : 2 * ((s+a)*(s+b)) = s*(2*s+a+b) + (s*(a+b)+2*a*b) := by ring
  have hu := norm_add_le (s*(2*s+a+b)) (s*(a+b)+2*a*b)
  rw [← hd, norm_mul, Complex.norm_two, norm_mul s, hs, he] at hu
  linarith


/-- Two marks already contradict the bound on Q, without the critical inequality. -/
theorem impossible_two (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1)
    (hbal : (u : ℂ)*a + (v : ℂ)*b = 0)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r)
    (hQ : ‖(u : ℂ)*pole a c + (v : ℂ)*pole b c‖ ≤ (1 / 25) * 10.4 / r) : False := by
  have hd : ‖(u : ℂ)*direct a c + (v : ℂ)*direct b c‖ * (2*r) ≤ 1 := by
    have he := direct_bound hr hc hu hv (le_refl (0 : ℝ)) (by simpa using hsum) ha hb ha
      (by simpa [Q] using hQ)
    simpa using he
  have hn := congrArg norm (two_numerator hc ha hb hsum hbal)
  rw [norm_neg, norm_one, norm_mul, norm_mul, ← mul_assoc] at hn
  have hr0 := radius_pos hc
  have hx := (mul_le_mul_of_nonneg_left (diff_bound hc ha)
    (norm_nonneg ((u : ℂ)*direct a c + (v : ℂ)*direct b c))).trans hd
  have hy := mul_le_mul hx (diff_bound hc hb) (norm_nonneg _) zero_le_one
  linarith

/-- Distance from the numerator zero is at most the product of the two
critical distances. This weaker estimate suffices since 38 r < 1. -/
theorem numerator_bound
    (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hQ : ‖Q a b s c u v w‖ ≤ (1 / 25) * 10.4 / r) :
    ‖c - (a+b+s)‖ ≤ ‖(c-a)*(c-b)‖ := by
  have hd := direct_bound hr hc hu hv hw hsum ha hb hs hQ
  have hn := three_numerator hc ha hb hs hsum hbal
  rw [← hn, norm_mul, norm_mul, norm_mul, norm_sub_rev a c, norm_sub_rev b c,
    norm_mul (c-a) (c-b), mul_left_comm]
  apply mul_le_of_le_one_right (by positivity)
  exact (mul_le_mul_of_nonneg_left (diff_bound hc hs) (norm_nonneg _)).trans hd

/-- The purely geometric last step, including points arbitrarily close to collision. -/
theorem critical_obstruction (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hE : ‖c - (a+b+s)‖ ≤ ‖(c-a)*(c-b)‖) : False := by
  let B := ‖(c-a)*(c-b)‖
  let E := c - (a+b+s)
  have hr0 := radius_pos hc
  have hB : 0 ≤ B := norm_nonneg _
  have h1 : ‖2*s+a+b‖ < 36 * B := by
    calc
      _ = ‖(2*c-a-b)-2*E‖ := by unfold E; congr 1; ring
      _ ≤ ‖2*c-a-b‖ + ‖2*E‖ := norm_sub_le _ _
      _ < 36 * B := by
        rw [norm_mul, Complex.norm_two]
        unfold E B
        linarith
  have h2 : ‖c+s‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have h3 : B < 38 * r * B := by
    calc
      _ = ‖(s+a)*(s+b) + E*(c+s)‖ := by unfold B E; congr 1; ring
      _ ≤ ‖(s+a)*(s+b)‖ + ‖E*(c+s)‖ := norm_add_le _ _
      _ < r * (36*B) + B * (2*r) := by
        rw [norm_mul E]
        exact add_lt_add_of_lt_of_le ((circle_product_le hr0 ha hb hs).trans_lt
          (mul_lt_mul_of_pos_left h1 hr0)) (mul_le_mul hE h2 (norm_nonneg _) hB)
      _ = _ := by ring
  exact (not_lt_of_ge (mul_le_of_le_one_left hB (show 38*r ≤ 1 by linarith))) h3

/-- Three points on the active circle cannot satisfy the two moment estimates. -/
theorem impossible_three (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hs : ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hQ : ‖Q a b s c u v w‖ ≤ (1 / 25) * 10.4 / r) : False :=
  critical_obstruction hr hc ha hb hs hcrit
    (numerator_bound hr hc hu hv hw hsum hbal ha hb hs hQ)

private theorem impossible_short
    (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1)
    (hbal : (u : ℂ)*a + (v : ℂ)*b = 0)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r)
    (hQ : ‖(u : ℂ)*pole a c + (v : ℂ)*pole b c‖ ≤ (1 / 25) * 10.4 / r) : False := by
  rcases hu.eq_or_lt with hu0 | hu0
  · have hv1 : v = 1 := by linarith
    exact mark_ne hc (hb (by linarith)) (by simpa [← hu0, hv1] using hbal)
  rcases hv.eq_or_lt with hv0 | hv0
  · have hu1 : u = 1 := by linarith
    exact mark_ne hc (ha hu0) (by simpa [← hv0, hu1] using hbal)
  exact impossible_two hr hc hu hv hsum hbal (ha hu0) (hb hv0) hQ

/-- The common weights may vanish on any subset of the marks.
The proof uses only the critical estimate, balance and the bound on Q. -/
theorem impossible (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hbal : (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s = 0)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r) (hs : 0 < w → ‖s‖ = r)
    (hcrit : ‖2*c-a-b‖ < 34 * ‖(c-a)*(c-b)‖)
    (hQ : ‖Q a b s c u v w‖ ≤ (1 / 25) * 10.4 / r) : False := by
  rcases hu.eq_or_lt with hu0 | hu0
  · subst u
    exact impossible_short hr hc hv hw (by simpa using hsum) (by simpa using hbal) hb hs
      (by simpa [Q] using hQ)
  rcases hv.eq_or_lt with hv0 | hv0
  · subst v
    exact impossible_short hr hc hu hw (by simpa using hsum) (by simpa using hbal) ha hs
      (by simpa [Q] using hQ)
  rcases hw.eq_or_lt with hw0 | hw0
  · subst w
    exact impossible_short hr hc hu hv (by simpa using hsum) (by simpa using hbal) ha hb
      (by simpa [Q] using hQ)
  exact impossible_three hr hc hu hv hw hsum hbal (ha hu0) (hb hv0) (hs hw0) hcrit hQ

end Goldberg.Geometry

end
