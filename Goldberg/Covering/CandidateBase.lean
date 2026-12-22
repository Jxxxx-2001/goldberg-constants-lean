import Goldberg.Covering.BarrierRealTransform
import Goldberg.Covering.CandidateFillMark

/-! The two distinguished boundary arcs are recognized directly in
the compactification coordinate. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set

private theorem real_endpoint {z : ℂ} (hr : z.re ∈ Icc (0:ℝ) 2) (hi : z.im = 0) :
    (compactify z).re ≤ lensMark := by
  have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hx : compactify z = (((z.re - Real.sqrt 2) / (z.re + Real.sqrt 2) : ℝ) : ℂ) := by
    rw [ofReal_div,ofReal_add,ofReal_sub,he]
    rfl
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [hx,ofReal_re,lensMark,div_le_div_iff₀ (add_pos_of_nonneg_of_pos hr.1 hs) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr.2 hs.le]

theorem compactify_axis {z : ℂ} (hz : z ∈ closedUpperQ) :
    normSq (compactify z) = 1 ↔ z.re = 0 := by
  have hr := hz.1.2.1.1
  have he := uncompact_re (compactify z)
  rw [uncompact_compactify hr] at he
  have hne : normSq (1 - compactify z) ≠ 0 :=
    (normSq_pos.mpr (sub_ne_zero.mpr (compactify_ne_one hr).symm)).ne'
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [he,div_eq_zero_iff,mul_eq_zero]
  grind

theorem compactify_base {z : ℂ} (hz : z ∈ closedUpperQ) :
    ((compactify z).im = 0 ∧ |(compactify z).re| ≤ lensMark ↔ z.im = 0) := by
  have hr := hz.1.2.1.1
  have he := uncompact_im (compactify z)
  rw [uncompact_compactify hr] at he
  constructor
  · intro h
    rw [he,h.1,mul_zero,zero_div]
  intro hi
  have h0 : (compactify z).im = 0 := by
    simp [compactify,rootTwo,div_im,hi]
  have h1 := compactify_ne_one hr
  have h2 := compactify_ne_neg_one hr hz.1.1
  have hτ := tau_uncompact h2 h1
  rw [uncompact_compactify hr] at hτ
  have hm : compactify (tau z) = -compactify z := by
    rw [hτ,compactify_uncompact (by rw [Ne,neg_eq_iff_eq_neg]; exact h2)]
  have hη : (tau z).im = 0 := by norm_num [tau,div_im,hi]
  have ht := real_endpoint hz.1.2.2 hη
  rw [hm,neg_re] at ht
  exact ⟨h0,abs_le.mpr ⟨neg_le.mp ht,real_endpoint hz.1.2.1 hi⟩⟩

end Goldberg.Barrier
