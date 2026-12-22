import Goldberg.DerivativeBounds.ModeSumLift

/-! The two exponential substitutions indexed by positive and negative powers.
Use the geometric coefficient majorants also for absolute convergence. -/
noncomputable section
namespace Goldberg.Annular
open PowerSeries

structure ExpControl (A : PowerSeries ℂ) (x y : ℝ) : Prop where
  zero : constantCoeff A = 0
  hx : 0 ≤ x
  hy : 0 ≤ y
  hy1 : y < 1
  coeff_succ : ∀ i : ℕ, ‖coeff (i+1) A‖ ≤ x * y ^ (i+1)

namespace ExpControl
variable {x y : ℝ} {A : PowerSeries ℂ} (h : ExpControl A x y)
include h

theorem coeff_le (n : ℕ) : ‖coeff n A‖ ≤ coeff n (geometricLiftMajorant x y) := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,h.zero]
  | succ n => rw [coeff_geometricLiftMajorant_succ]; exact h.coeff_succ n

theorem coeff_sum {u : ℂ} (hu : ‖u‖ = 1) :
    Summable (fun n ↦ coeff n A * u ^ n) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h.hy h.hy1).mul_left x) ?_
  intro i
  rw [norm_mul,norm_pow,hu,one_pow,mul_one]
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,h.zero,h.hx]
  | succ n => exact h.coeff_succ n

theorem exp_sum {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun n ↦ exponentialCoeffs A n * u ^ n)
      (Complex.exp (∑' n, coeff n A * u ^ n)) :=
  hasSum_coeff_formalExp_eval h.zero h.hx h.hy h.hy1 hu.le h.coeff_le (h.coeff_sum hu).hasSum

theorem mass : Summable (fun n ↦ ‖exponentialCoeffs A n‖) ∧
    (∑' n, ‖exponentialCoeffs A n‖) ≤ Real.exp (x*y/(1-y)) := by
  have hs := hasSum_geometricExpCoeff h.hx h.hy h.hy1
  have hh := exponentialCoeffs_le h.zero h.coeff_succ
  have ha := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hh hs.summable
  exact ⟨ha, (ha.tsum_le_tsum hh hs.summable).trans_eq hs.tsum_eq⟩

end ExpControl

namespace LiftControl
variable {L : ℂ → ℂ} {r J t P S E : ℝ} (h : LiftControl L r J t P S E)
include h

theorem exp_pos {j : ℕ} {k : ℤ} (hk : ‖(k:ℂ)‖ = (j:ℝ)) :
    ExpControl (posInput (circularLaurentCoeff L t) t k) (j*P) t := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply]; simp [posInput],
    mul_nonneg (Nat.cast_nonneg _) h.P_nonneg,h.tpos.le,h.ht,?_⟩
  intro i
  simp only [posInput, coeff_mk, Nat.succ_ne_zero, ite_false, norm_mul, norm_pow, hk,
    Complex.norm_real, Real.norm_of_nonneg h.tpos.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.coeff_le i).1 (Nat.cast_nonneg _)) (pow_nonneg h.tpos.le _)

theorem exp_neg {j : ℕ} {k : ℤ} (hk : ‖(k:ℂ)‖ = (j:ℝ)) :
    ExpControl (negInput (circularLaurentCoeff L t) t k) (j*S) (r/t) := by
  have ht₀ := h.tpos
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply]; simp [negInput],
    mul_nonneg (Nat.cast_nonneg _) h.S_nonneg,(div_pos h.hr ht₀).le,
    (div_lt_one ht₀).mpr h.hrt,?_⟩
  intro i
  simp only [negInput, coeff_mk, Nat.succ_ne_zero, ite_false, norm_mul, norm_div,
    norm_pow,hk,Complex.norm_real,Real.norm_of_nonneg ht₀.le]
  rw [div_pow,← mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.coeff_le i).2 (Nat.cast_nonneg _)) (by positivity)

theorem exp_control (j : ℕ) :
    Real.exp (j*P*t/(1-t)) * Real.exp (j*S*(r/t)/(1-r/t)) ≤ E ^ j := by
  have ht₀ := h.tpos
  have hid : (j:ℝ)*P*t/(1-t) + j*S*(r/t)/(1-r/t) =
      j * (P*t/(1-t) + S*r/(t-r)) := by
    rw [show 1 - r/t = (t-r)/t by field_simp]
    have htr := sub_pos.mpr h.hrt
    have ht1 := sub_pos.mpr h.ht
    field_simp
  rw [← Real.exp_add,hid, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h.boundE j

theorem exp_split {j : ℕ} {k : ℤ} (hk : ‖(k:ℂ)‖ = (j:ℝ)) {u : ℂ} (hu : ‖u‖ = 1) :
    let l := circularLaurentCoeff L t
    (∑' n, coeff n (posInput l t k) * u ^ n) +
      (∑' n, coeff n (negInput l t k) * (u⁻¹) ^ n) =
      (k:ℂ) * (L ((t:ℂ)*u) - l 0) := by
  let l := circularLaurentCoeff L t
  let p (n : ℕ) := coeff n (posInput l t k) * u ^ n
  let q (n : ℕ) := coeff n (negInput l t k) * (u⁻¹) ^ n
  have hp : Summable p := (h.exp_pos hk).coeff_sum hu
  have hq : Summable q := (h.exp_neg hk).coeff_sum (by rw [norm_inv,hu,inv_one])
  have hp0 : p 0 = 0 := by simp [p,posInput]
  have hq0 : q 0 = 0 := by simp [q,negInput]
  let v (i : ℤ) := (k:ℂ) * (scaledCoeff L t i * u ^ i)
  have hpos (n : ℕ) : v ((n:ℤ)+1) = p (n+1) := by
    simp only [v,scaledCoeff,p,posInput,l,coeff_mk,Nat.succ_ne_zero,ite_false,
      ← Nat.cast_add_one,zpow_natCast]
    ring
  have hneg (n : ℕ) : v (-((n:ℤ)+1)) = q (n+1) := by
    simp only [v,scaledCoeff,q,negInput,l,coeff_mk,Nat.succ_ne_zero,ite_false,
      ← Nat.cast_add_one,zpow_neg,zpow_natCast,inv_pow,div_eq_mul_inv]
    ring
  have h0 : v 0 = (k:ℂ) * l 0 := by simp [v,scaledCoeff,l]
  have hpn : Summable (fun n : ℕ ↦ v ((n:ℤ)+1)) := by
    simp only [hpos]
    exact (summable_nat_add_iff 1).mpr hp
  have hqn : Summable (fun n : ℕ ↦ v (-((n:ℤ)+1))) := by
    simp only [hneg]
    exact (summable_nat_add_iff 1).mpr hq
  have hh : (k : ℂ) * L ((t:ℂ)*u) = ∑' i, v i := by
    rw [← h.eval_series hu]
    simp only [Modes.eval,series,id_eq,v,tsum_mul_left]
  rw [tsum_of_add_one_of_neg_add_one hpn hqn] at hh
  simp only [hpos,hneg,h0] at hh
  change (∑' n, p n) + (∑' n, q n) = (k:ℂ) * (L ((t:ℂ)*u) - l 0)
  rw [hp.tsum_eq_zero_add,hq.tsum_eq_zero_add,hp0,hq0,mul_sub,hh]
  ring

end LiftControl
end Goldberg.Annular
