import Goldberg.Covering.BarrierRealThreshold
import Goldberg.Covering.BarrierRealPoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas

/-! Harmonic test function on the doubly bounded strip. On the right-hand
vertical side its complementary boundary value is the rational function
checked by the two chart certificates. -/
noncomputable section
namespace Goldberg.Barrier
open Complex
set_option maxHeartbeats 800000

def tau (z : ℂ) : ℂ := 2/z

@[simp] theorem tau_tau (z : ℂ) : tau (tau z) = z := by
  by_cases h : z = 0
  · simp [h,tau]
  unfold tau
  field_simp

def pair (p : ℝ) (z : ℂ) := ((p:ℂ)-z)⁻¹ - ((p:ℂ)+z)⁻¹
def atom (q : ℚ × ℚ) (z : ℂ) := ((q.2:ℝ):ℂ) * pair q.1 z
def reg (l : List (ℚ × ℚ)) (z : ℂ) := (l.map (fun q => atom q z)).sum
def H (z : ℂ) : ℂ := ((b:ℝ):ℂ) * z + reg poles z
def V (z : ℂ) : ℝ := (H z + H (tau z)).re

@[simp] theorem V_tau (z : ℂ) : V (tau z) = V z := by
  simp only [V,tau_tau,add_comm]

theorem all_poles : ∀ q ∈ poles, (3:ℝ) ≤ q.1 := by
  have h : ∀ q ∈ poles, 3 ≤ q.1 := by decide +kernel
  intro q hq
  exact_mod_cast h q hq

private theorem tau_pair {z : ℂ} {p : ℝ} (hp : 3 ≤ p) (hz : z.re = 2) :
    pair p (tau z) = ((2 / p^2 : ℝ):ℂ) *
      ((z - ((2/p:ℝ):ℂ))⁻¹ + (z + ((2/p:ℝ):ℂ))⁻¹) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hp' : (p:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hA : (p:ℂ)*z-2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp [hz] at he
    linarith
  have hB : (p:ℂ)*z+2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp [hz] at he
    linarith
  unfold pair tau
  push_cast
  rw [show (p:ℂ) - 2/z = ((p:ℂ)*z-2)/z by field_simp,
      show (p:ℂ) + 2/z = ((p:ℂ)*z+2)/z by field_simp,
      show z - 2/(p:ℂ) = ((p:ℂ)*z-2)/p by field_simp,
      show z + 2/(p:ℂ) = ((p:ℂ)*z+2)/p by field_simp]
  field_simp
  ring

private def quad : ℚ × ℚ → List (ℚ × ℚ) :=
  fun (p,c) => [(p-2,c*(p-2)),(p+2,-c*(p+2)),(2-2/p,2*c*(2-2/p)/p^2),
      (2+2/p,2*c*(2+2/p)/p^2)]

private theorem inv_re_aux (z : ℂ) : z⁻¹.re = z.re / (z.im^2 + z.re^2) := by
  rw [inv_re, normSq_apply]
  ring

private theorem atom_pair {z : ℂ} (hz : z.re = 2) (q : ℚ × ℚ)
    (hp : (3:ℝ) ≤ q.1) :
    (atom q z).re + (atom q (tau z)).re =
      ((quad q).map (rationalTerm (z.im^2))).sum := by
  rcases q with ⟨p,c⟩
  change (3:ℝ) ≤ p at hp
  dsimp only [atom,quad]
  rw [tau_pair hp hz]
  simp only [pair, Complex.re_ofReal_mul, sub_re, add_re, inv_re_aux, ofReal_re,
    sub_im, add_im, ofReal_im, hz, zero_sub, neg_sq, sub_zero, add_zero, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,rationalTerm]
  push_cast
  ring

private theorem reg_pair {z : ℂ} (hz : z.re = 2) (l : List (ℚ × ℚ))
    (hp : ∀ q ∈ l, (3:ℝ) ≤ q.1) :
    (reg l z).re + (reg l (tau z)).re =
      ((l.flatMap quad).map (rationalTerm (z.im^2))).sum := by
  induction l with
  | nil => simp [reg]
  | cons q l ih =>
    have hq := atom_pair hz q (hp q (by simp))
    have hl := ih (fun w hw => hp w (by simp [hw]))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,← hq,← hl]
    simp only [reg,List.map_cons,List.sum_cons,add_re]
    ring

theorem V_right {z : ℂ} (hz : z.re = 2) : V z < 1 := by
  have he : V z = 2*(b:ℝ) + boundarySum (z.im^2) := by
    have ht : (tau z).re = 4/(z.im^2+4) := by
      rw [tau,div_eq_mul_inv, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
        Complex.re_ofReal_mul,inv_re_aux,hz]
      ring
    change (H z + H (tau z)).re =
      2*(b:ℝ) + (((2,4*b)::poles.flatMap quad).map (rationalTerm (z.im^2))).sum
    rw [List.map_cons,List.sum_cons,← reg_pair hz poles all_poles]
    simp only [H,add_re,Complex.re_ofReal_mul,hz,ht,rationalTerm]
    push_cast
    ring
  rw [he]
  linarith [boundarySum_lt (sq_nonneg z.im)]

private theorem reg_zero {z : ℂ} (hz : z.re = 0) (l : List (ℚ × ℚ)) :
    (reg l z).re = 0 := by
  induction l with
  | nil => simp [reg]
  | cons q l ih =>
    change (atom q z + reg l z).re = 0
    rw [add_re,ih]
    simp [atom,pair,normSq_apply,hz]

theorem V_axis {z : ℂ} (hz : z.re = 0) : V z = 0 := by
  have ht : (tau z).re = 0 := by simp [tau,div_eq_mul_inv,Complex.mul_re, inv_re,hz]
  simp only [V,H,add_re,Complex.re_ofReal_mul,reg_zero hz,reg_zero ht,hz,ht,mul_zero,add_zero]
end Goldberg.Barrier
