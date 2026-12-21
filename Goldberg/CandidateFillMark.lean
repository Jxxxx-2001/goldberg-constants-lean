import Goldberg.CandidateNormalized

/-! Position of the corner of the compactified polygon. -/
noncomputable section
namespace Goldberg.Barrier
open Set Complex

def lensMark : ℝ := (2 - Real.sqrt 2) / (2 + Real.sqrt 2)

theorem lensMark_pos : 0 < lensMark := by
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact div_pos (sub_pos.mpr hs) (by positivity)

theorem lensMark_lt : lensMark < 1 := by
  rw [lensMark,div_lt_one (by positivity)]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]

theorem lens_base {x : ℝ} (hx : |x| ≤ lensMark) : (x:ℂ) ∈ frontier lens := by
  have h1 := hx.trans lensMark_lt.le
  rw [lens,lens_pair.frontier_iff,ofReal_re,ofReal_im]
  refine ⟨abs_le.mp h1,Or.inl ?_⟩
  unfold lensBottom
  symm
  apply Real.sqrt_eq_zero_of_nonpos
  rw [sub_nonpos,le_div_iff₀ (by positivity),← sq_abs x]
  rw [lensMark,le_div_iff₀ (by positivity)] at hx
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)]

def cap (t : ℝ) := point t (lensTop t)

theorem cap_mem {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : cap t ∈ frontier lens := by
  rw [lens,lens_pair.frontier_iff,cap,point_re,point_im]
  exact ⟨ht,Or.inr rfl⟩

@[simp] theorem cap_re (t : ℝ) : (cap t).re = t := point_re _ _
@[simp] theorem cap_im (t : ℝ) : (cap t).im = lensTop t := point_im _ _
@[simp] theorem cap_one : cap 1 = 1 := by simp [cap,point,lensTop]
@[simp] theorem cap_neg_one : cap (-1) = -1 := by simp [cap,point,lensTop]
@[simp] theorem cap_zero : cap 0 = I := by simp [cap,point,lensTop]

theorem cap_norm {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : normSq (cap t) = 1 := by
  rw [normSq_apply,cap_re,cap_im,←sq,←sq,lensTop,Real.sq_sqrt (by nlinarith [ht.1,ht.2])]
  ring

theorem cap_of_frontier {w : ℂ} (hw : w ∈ frontier lens) (hn : normSq w = 1) :
    cap w.re = w := by
  have hi := (closure_lens_iff.mp (frontier_subset_closure hw)).1
  rw [normSq_apply,←sq,←sq] at hn
  apply Complex.ext (cap_re _)
  rw [cap_im,lensTop,show 1 - w.re ^ 2 = w.im ^ 2 by linarith,Real.sqrt_sq hi]

end Goldberg.Barrier
