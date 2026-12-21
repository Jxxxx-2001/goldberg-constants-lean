import Goldberg.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
/-! Rotation invariance on the open disk and quantitative localization. -/
noncomputable section
namespace Goldberg
open Set Complex
open scoped ComplexConjugate
variable {f h : ℂ → ℂ} {a b s u : ℂ}

private theorem unit_mul {u z : ℂ} (hu : ‖u‖ = 1) : ‖u*z‖ = ‖z‖ := by
  rw [norm_mul,hu,one_mul]

theorem Rotated.norm_set (he : Rotated f h) :
    (fun z : ℂ => ‖z‖) '' marked f = (fun z : ℂ => ‖z‖) '' marked h := by
  obtain ⟨u,hu,he⟩ := he
  ext r
  constructor
  · rintro ⟨z,⟨hz,hzv⟩,rfl⟩
    refine ⟨u*z,⟨mem_disk.mpr ((unit_mul hu).trans_lt (mem_disk.mp hz)),?_⟩,unit_mul hu⟩
    rwa [he hz] at hzv
  · rintro ⟨z,⟨hz,hzv⟩,rfl⟩
    have hn : ‖u⁻¹*z‖ = ‖z‖ := unit_mul (by rw [norm_inv, hu, inv_one])
    have hm := mem_disk.mpr (hn.trans_lt (mem_disk.mp hz))
    have heq : f (u⁻¹*z) = h z := by
      rw [he hm]
      change h (u*(u⁻¹*z)) = h z
      rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))]
    exact ⟨u⁻¹*z,⟨hm,by rwa [heq]⟩,hn⟩

theorem Rotated.radius (he : Rotated f h) : Goldberg.radius f = Goldberg.radius h :=
  congrArg sSup he.norm_set

theorem ExtremalForm.radius (he : ExtremalForm f h) : Goldberg.radius f = Goldberg.radius h := by
  rcases he with h1 | h2
  · exact h1.radius
  · simpa only [radius_swap] using h2.radius

theorem delta_identity (a b : ℂ) :
    ‖1-conj a*b‖^2 = ‖a-b‖^2 + (1-‖a‖^2)*(1-‖b‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem delta_sq_bound {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hr : r ≤ 1) :
    delta a b ^ 2 ≤ 4 * r ^ 2 := by
  have h0 := (norm_nonneg a).trans ha
  have hh : 0 ≤ 1 - r^2 := by nlinarith
  have hu : 1-r^2 ≤ 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  have hv : 1-r^2 ≤ 1-‖b‖^2 := by nlinarith [norm_nonneg b]
  have hmul : (1-r^2)^2 ≤ (1-‖a‖^2)*(1-‖b‖^2) := by
    rw [sq (1-r^2)]
    exact mul_le_mul hu hv hh (hh.trans hu)
  have hl : ‖a-b‖ ≤ 2*r := by linarith [norm_sub_le a b]
  have hd : ‖a-b‖^2 ≤ 4*r^2 := by nlinarith [norm_nonneg (a-b)]
  rw [delta,norm_div,div_pow]
  by_cases hn : ‖1-conj a*b‖ = 0
  · rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0), div_zero]
    positivity
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn), delta_identity]
  have hscale := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4*r^2 by positivity)
  have haux := mul_le_mul_of_nonneg_right hd (sq_nonneg (1-r^2))
  nlinarith [mul_nonneg (sq_nonneg ‖a-b‖) (show 0 ≤ (1+r^2)^2-1 by nlinarith [sq_nonneg (r^2)])]

theorem Triple.penalty_lower (h : Triple f a b s) :
    radius f - (4/25 : ℝ) * radius f ^ 2 ≤ penalty f a b := by
  have hv := delta_sq_bound (a := a) (b := b)
    (le_radius (h.marked.mpr (by simp))) (le_radius (h.marked.mpr (by simp)))
    (radius_le_one h.admissible)
  unfold penalty
  linarith

theorem Triple.localize (h : Triple f a b s) (he : penalty f a b ≤ 0.0253) :
    radius f < 0.0255 := by
  by_contra! ht
  have hhi := radius_le_one h.admissible
  have hpos := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1 - (4/25 : ℝ) * (radius f + 0.0255) by linarith)
  nlinarith [h.penalty_lower]

theorem penalty_le (f : ℂ → ℂ) (a b : ℂ) : penalty f a b ≤ radius f :=
  sub_le_self _ (by positivity)

theorem delta_ne_zero (ha : a ∈ disk) (hb : b ∈ disk) (hab : a ≠ b) : delta a b ≠ 0 := by
  have hlt : ‖conj a*b‖ < 1 := by
    rw [norm_mul,Complex.norm_conj]
    calc
      _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right (mem_disk.mp ha).le (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact mem_disk.mp hb
  have hn : 1 - conj a*b ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hlt
    exact lt_irrefl _ hlt
  exact norm_ne_zero_iff.mpr (div_ne_zero (sub_ne_zero.mpr hab) hn)
end Goldberg
