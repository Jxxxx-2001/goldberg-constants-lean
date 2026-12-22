import Goldberg.Covering.BarrierRealBoundary

/-! Exact value of the harmonic comparison function at the fixed point. -/
noncomputable section
namespace Goldberg.Barrier
open Complex
def rootTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem rootTwo_sq : rootTwo ^ 2 = 2 := by
  rw [rootTwo,← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem rootTwo_ne : rootTwo ≠ 0 := by
  intro h
  have hh := rootTwo_sq
  norm_num [h] at hh

@[simp] theorem rootTwo_tau : tau rootTwo = rootTwo := by
  rw [tau,div_eq_iff rootTwo_ne,←sq,rootTwo_sq]

private theorem pair_rootTwo {p : ℝ} (hp : 3 ≤ p) :
    pair p rootTwo = 2 * rootTwo / ((p:ℂ)^2 - 2) := by
  have hp' : (p:ℂ)^2 - 2 ≠ 0 := by
    have h : p^2 - 2 ≠ 0 := by nlinarith
    exact_mod_cast h
  have hh : ((p:ℂ)-rootTwo)*((p:ℂ)+rootTwo) = (p:ℂ)^2-2 := by
    rw [← rootTwo_sq]
    ring
  have h₁ : (p:ℂ)-rootTwo ≠ 0 := left_ne_zero_of_mul (hh.trans_ne hp')
  have h₂ : (p:ℂ)+rootTwo ≠ 0 := right_ne_zero_of_mul (hh.trans_ne hp')
  rw [pair,← hh]
  field_simp
  ring

private theorem sum_rootTwo (l : List (ℚ × ℚ))
    (hp : ∀ q ∈ l, (3:ℝ) ≤ q.1) (a : ℚ) :
    ((a:ℝ):ℂ) * rootTwo + 2 * reg l rootTwo =
      (((l.foldl (fun x (p,c) => x+4*c/(p^2-2)) a:ℚ):ℝ):ℂ) * rootTwo := by
  induction l generalizing a with
  | nil => simp [reg]
  | cons q l ih =>
    rcases q with ⟨p,c⟩
    have h : 3 ≤ (p:ℝ) := hp (p,c) (by simp)
    have hi := ih (fun q hq => hp q (by simp [hq])) (a+4*c/(p^2-2))
    rw [List.foldl_cons]
    dsimp only
    rw [← hi]
    change _ + 2 * (((c:ℝ):ℂ) * pair (p:ℝ) rootTwo + reg l rootTwo) = _
    rw [pair_rootTwo h]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow]
    push_cast
    ring

theorem V_center : V rootTwo = Real.sqrt 2 * centerFactor := by
  have h : H rootTwo + H (tau rootTwo) = (centerFactor:ℂ) * rootTwo := by
    rw [rootTwo_tau,H,centerFactor,← sum_rootTwo poles all_poles]
    push_cast
    ring
  rw [V,h,Complex.re_ofReal_mul,rootTwo,Complex.ofReal_re,mul_comm]
end Goldberg.Barrier
