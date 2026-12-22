import Goldberg.Monodromy.TraceGeometry
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Int.Units

/-! The expanding eigenvalue gives an oriented conjugacy for both signs of the trace. -/
noncomputable section
namespace Goldberg.Outer
open Set
open scoped MatrixGroups

theorem eigenvalues {T K : ℝ} (hk : 1 < K) (ht : |T| = 2 * K) :
    ∃ p q : ℝ, p+q = T ∧ p*q = 1 ∧ p^2 = Real.exp (2*Real.arcosh K) ∧ p ≠ q := by
  let a := Real.arcosh K
  have ha : 0 < a := Real.arcosh_pos hk
  have hp : Real.exp a + Real.exp (-a) = 2 * K := by
    have h := Real.cosh_arcosh hk.le
    rw [Real.cosh_eq] at h
    dsimp only [a]
    linarith
  have hq : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he : Real.exp a ^ 2 = Real.exp (2*Real.arcosh K) := by
    rw [sq, ← Real.exp_add, two_mul]
  have hne : Real.exp a ≠ Real.exp (-a) :=
    (Real.exp_lt_exp.mpr (show -a < a by linarith)).ne'
  rcases le_total 0 T with h | h
  · rw [abs_of_nonneg h] at ht
    exact ⟨_,_,hp.trans ht.symm,hq,he,hne⟩
  rw [abs_of_nonpos h] at ht
  exact ⟨-Real.exp a,-Real.exp (-a),by linarith,by rw [neg_mul_neg,hq], by rw [neg_sq,he],
    fun e => hne (neg_injective e)⟩

def conjugacy (c d p q : ℝ) (z : ℂ) : ℂ :=
  (↑(c*(q-p)) : ℂ) * ((c*z+d-q)/(c*z+d-p))

theorem hnz {c : ℝ} (hc : c ≠ 0) (d p : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (c*z + d - p : ℂ) ≠ 0 := by
  intro e
  have h := congrArg Complex.im e
  simp [Complex.mul_im,hc,hz.ne'] at h

theorem conjugacy_pos {c : ℝ} (hc : c ≠ 0) (d : ℝ) {p q : ℝ} (hp : p ≠ q)
    {z : ℂ} (hz : 0 < z.im) : 0 < (conjugacy c d p q z).im := by
  have hn := Complex.normSq_pos.mpr (hnz hc d p hz)
  have he : (conjugacy c d p q z).im =
      (c*(q-p))^2 * z.im / Complex.normSq ((c:ℂ)*z+d-p) := by
    simp only [conjugacy, Complex.mul_im, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re]
    ring
  rw [he]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr hp.symm))) hz) hn

theorem conjugacy_holo {c : ℝ} (hc : c ≠ 0) (d p q : ℝ)
    {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (conjugacy c d p q) z := by
  have hm := ((differentiableAt_id (𝕜 := ℂ) (x := z)).const_mul (c:ℂ)).add_const (d:ℂ)
  exact (((hm.sub_const (q:ℂ)).div (hm.sub_const (p:ℂ)) (hnz hc d p hz))).const_mul _

private theorem ratio_eq {p q y Y : ℂ} (hpq : p*q=1) (hy : y-p ≠ 0) (hY : Y-p ≠ 0)
    (he : Y*y = (p+q)*y-1) :
    (Y-q)/(Y-p) = p^2 * ((y-q)/(y-p)) := by
  rw [← mul_div_assoc, div_eq_div_iff hY hy]
  have hx : (Y-q)*y = p*(y-q) := by linear_combination he + hpq
  have hx' : (Y-p)*y = q*(y-p) := by linear_combination he + hpq
  have hne : y ≠ 0 := by
    intro e
    simp [e] at he
  apply mul_right_cancel₀ hne
  calc
    _ = p * (y-q) * (y-p) := by rw [mul_right_comm, hx]
    _ = p^2 * (y-q) * (q*(y-p)) := by
      linear_combination -p*(y-q)*(y-p)*hpq
    _ = _ := by rw [← hx', mul_assoc (p^2 * (y-q))]

theorem conjugacy_action {a b c d p q : ℝ} (hc : c ≠ 0) (hdet : a*d-b*c = 1)
    (ht : p+q = a+d) (hp : p*q = 1) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (he : w = (a*z+b)/(c*z+d)) :
    conjugacy c d p q w = (↑(p^2) : ℂ) * conjugacy c d p q z := by
  have hn : (c*z+d:ℂ) ≠ 0 := by simpa using hnz hc d 0 hz
  have ew := (eq_div_iff hn).mp he
  have hdet' : (a:ℂ)*d - b*c = 1 := by exact_mod_cast hdet
  have ht' : (p:ℂ) + q = a + d := by exact_mod_cast ht
  have hp' : (p:ℂ)*q = 1 := by exact_mod_cast hp
  have h : ((c:ℂ)*w+d)*(c*z+d) = ((p:ℂ)+q)*(c*z+d)-1 := by
    rw [ht']
    linear_combination (c:ℂ)*ew - hdet'
  unfold conjugacy
  rw [ratio_eq hp' (hnz hc d p hz) (hnz hc d p hw) h, Complex.ofReal_pow,mul_left_comm]

end Goldberg.Outer
