import Mathlib.Tactic.LinearCombination
import Goldberg.Covering.BarrierRealChart
import Goldberg.Covering.BarrierRealLens

/-! The Cayley transformation about the marked boundary point. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set

def compactify (z : ℂ) := (z-rootTwo)/(z+rootTwo)
def uncompact (z : ℂ) := rootTwo*((1+z)/(1-z))

theorem rootTwo_pos : 0 < rootTwo.re := by
  rw [rootTwo,ofReal_re]; positivity

theorem compactify_ne {z : ℂ} (h : 0 ≤ z.re) : z+rootTwo ≠ 0 := by
  intro he
  have h' := congrArg Complex.re he
  rw [add_re,zero_re] at h'
  linarith [rootTwo_pos]

theorem compactify_holo {z : ℂ} (h : 0 ≤ z.re) : AnalyticAt ℂ compactify z :=
by
  have ha : AnalyticAt ℂ (fun w : ℂ => w-rootTwo) z :=
    analyticAt_id.sub (analyticAt_const (v := rootTwo))
  have hb : AnalyticAt ℂ (fun w : ℂ => w+rootTwo) z :=
    analyticAt_id.add (analyticAt_const (v := rootTwo))
  exact ha.div hb (compactify_ne h)

theorem compactify_center : compactify rootTwo = 0 := by simp [compactify]

theorem compactify_ne_one {z : ℂ} (h : 0 ≤ z.re) : compactify z ≠ 1 := by
  intro he
  rw [compactify,div_eq_iff (compactify_ne h),one_mul] at he
  exact rootTwo_ne (by linear_combination (-1/2:ℂ) * he)

theorem compactify_ne_neg_one {z : ℂ} (h : 0 ≤ z.re) (hz : z ≠ 0) : compactify z ≠ -1 := by
  intro he
  rw [compactify,div_eq_iff (compactify_ne h)] at he
  exact hz (by linear_combination (1/2:ℂ) * he)

theorem uncompact_compactify {z : ℂ} (h : 0 ≤ z.re) : uncompact (compactify z) = z := by
  have hd : 1-compactify z ≠ 0 := sub_ne_zero.mpr (compactify_ne_one h).symm
  rw [uncompact,← mul_div_assoc,div_eq_iff hd,compactify]
  have hn := compactify_ne h
  field_simp
  ring

theorem uncompact_add_ne {z : ℂ} (hz : z ≠ 1) : uncompact z+rootTwo ≠ 0 := by
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [uncompact,show rootTwo*((1+z)/(1-z))+rootTwo = 2*rootTwo/(1-z) by field_simp; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero rootTwo_ne) hd

theorem compactify_uncompact {z : ℂ} (hz : z ≠ 1) : compactify (uncompact z) = z := by
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [compactify,div_eq_iff (uncompact_add_ne hz),uncompact]
  field_simp
  ring

theorem tau_uncompact {z : ℂ} (hl : z ≠ -1) (hr : z ≠ 1) :
    tau (uncompact z) = uncompact (-z) := by
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr hr.symm
  have he : 1+z ≠ 0 := by
    intro h
    apply hl
    linear_combination h
  rw [tau,uncompact,uncompact,sub_neg_eq_add,← sub_eq_add_neg,← rootTwo_sq]
  have hh := rootTwo_ne
  field_simp

theorem uncompact_re (z : ℂ) :
    (uncompact z).re = Real.sqrt 2*(1-normSq z)/normSq (1-z) := by
  rw [uncompact,rootTwo,re_ofReal_mul,div_eq_mul_inv,mul_re,inv_re,inv_im]
  simp only [add_re,add_im,sub_re,sub_im,one_re,one_im,normSq_apply]
  ring

theorem uncompact_im (z : ℂ) :
    (uncompact z).im = 2*Real.sqrt 2*z.im/normSq (1-z) := by
  rw [uncompact,rootTwo,im_ofReal_mul,div_eq_mul_inv,mul_im,inv_re,inv_im]
  simp only [add_re,add_im,sub_re,sub_im,one_re,one_im]
  ring

end Goldberg.Barrier
