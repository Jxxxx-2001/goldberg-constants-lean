import Goldberg.DerivativeBounds.NodeThetaAxes
import Goldberg.DerivativeBounds.NodeThetaSymmetry
import Mathlib.Tactic.LinearCombination

/-! Inversion about the cusp 3, used on the middle circle of H₂. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

theorem theta_flip {z : ℂ} (hz : z ≠ 0) :
    jacobiTheta (-1/z) ^ 4 = -(z^2)*jacobiTheta z ^ 4 := by
  have h := charTheta_inversion 0 hz
  rw [charTheta_zero,charTheta_zero] at h
  have h1 : (-I*z)^(1/2:ℂ) ≠ 0 := by
    rw [Ne,cpow_eq_zero_iff,not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz)
  have ha : ((-I*z)^(1/2:ℂ))^2 = -I*z := by
    rw [← Complex.cpow_mul_nat]
    norm_num
  rw [← (eq_div_iff h1).mp h,mul_pow,show (4:ℕ)=2*2 by decide,
    pow_mul ((-I*z)^(1/2:ℂ)),ha,mul_pow,neg_sq,I_sq]
  ring

theorem shifted_theta (z : ℂ) : jacobiTheta (3+z+1) = jacobiTheta z := by
  rw [show 3+z+1 = 2+(2+z) by ring,jacobiTheta_two_add,jacobiTheta_two_add]

theorem inverted_product {z z' A B : ℂ}
    (hz : (z-3)*(z'-3) = -1) (ht : B * (-(z-3)^2) = A) :
    B * jacobiTheta (z'+1)^4 = A * jacobiTheta (z+1)^4 := by
  have hn : z-3 ≠ 0 := fun h => by rw [h,zero_mul] at hz; norm_num at hz
  have hm : z'-3 = -1/(z-3) := (eq_div_iff hn).mpr (by rwa [mul_comm])
  have aux (x : ℂ) : jacobiTheta (x+1) = jacobiTheta (x-3) := by
    simpa only [add_sub_cancel] using shifted_theta (x-3)
  rw [aux,aux z,hm,theta_flip hn,← mul_assoc,ht]

def reduced (d z : ℂ) := 2 + d*(z-1)/(z+1)
def rate (a z : ℂ) := 2*a*z/(1+z)^2

theorem reduced_eq {d z : ℂ} (hd : d^2 = 2) (hz : z+1 ≠ 0) :
    reduced d z - 3 = (z-(d+1)^2) / ((d+1)*(z+1)) := by
  have h : d+1 ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_left hh] at hd
    norm_num at hd
  unfold reduced
  field_simp
  linear_combination z*hd

theorem flip_algebra {d z u : ℂ} (hd : d^2=2) (hz : z+1 ≠ 0) (hu : u+1 ≠ 0)
    (hn : z ≠ 0) (h : z*u = -(d+1)^2) (a : ℂ) :
    (reduced d z-3)*(reduced d u-3) = -1 ∧
    rate a u * (-(reduced d z-3)^2) = rate a z := by
  have hh : d+1 ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at hd
    norm_num at hd
  rw [reduced_eq hd hz,reduced_eq hd hu]
  have he : z - (d+1)^2 = z*(u+1) := by linear_combination -h
  have hf : u - (d+1)^2 = u*(z+1) := by linear_combination -h
  rw [he,hf,rate,rate,add_comm 1 u,add_comm 1 z]
  constructor
  · field_simp
    linear_combination h
  · field_simp
    linear_combination -a*h

end Goldberg.Node
