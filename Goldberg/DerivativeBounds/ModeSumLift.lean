import Goldberg.DerivativeBounds.ModeSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Recover L on an interior circle from the actual degree-one annulus lift.
Both signs are absolutely summable and the nonpositive part projects to zero. -/
noncomputable section
namespace Goldberg.Annular
open AddCircle Set
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def xi (L : ℂ → ℂ) (t : ℝ) : ℝ := -(circularLaurentCoeff L t 0).re

structure LiftControl (L : ℂ → ℂ) (r J t P S E : ℝ) : Prop where
  hr : 0 < r
  hJ : 0 < J
  hrt : r < t
  ht : t < 1
  holo : ∀ w : ℂ, ‖w‖ ∈ Ioo r 1 → DifferentiableAt ℂ L w
  maps : ∀ w : ℂ, ‖w‖ ∈ Ioo r 1 → ‖w * Complex.exp (L w)‖ ∈ Ioo J 1
  boundP : 2 * (xi L t + r * (Real.log (r/J) - xi L t)) / (1 - r^2) ≤ P
  boundS : 2 * (Real.log (r/J) - xi L t + r * xi L t) / (1 - r^2) ≤ S
  boundE : Real.exp (P*t/(1-t) + S*r/(t-r)) ≤ E

def scaledCoeff (L : ℂ → ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  (t : ℂ)^k * circularLaurentCoeff L t k

namespace LiftControl
variable {L : ℂ → ℂ} {r J t P S E : ℝ} (h : LiftControl L r J t P S E)
include h

theorem tpos : 0 < t := h.hr.trans h.hrt

theorem coeff_le (n : ℕ) :
    ‖circularLaurentCoeff L t ↑(n+1 : ℕ)‖ ≤ P ∧
    ‖circularLaurentCoeff L t (-(↑(n+1 : ℕ) : ℤ))‖ ≤ S * r^(n+1) :=
  circularLiftCoefficientBounds h.hr (h.hrt.trans h.ht) ⟨h.hrt,h.ht⟩ h.hJ h.holo h.maps
    (Nat.succ_pos n) h.boundP h.boundS

theorem P_nonneg : 0 ≤ P := (norm_nonneg _).trans (h.coeff_le 0).1
theorem S_nonneg : 0 ≤ S := nonneg_of_mul_nonneg_left
  ((norm_nonneg _).trans (h.coeff_le 0).2) (pow_pos h.hr _)
theorem E_pos : 0 < E := (Real.exp_pos _).trans_le h.boundE

theorem pos_scaled (n : ℕ) :
    ‖scaledCoeff L t ((n : ℤ)+1)‖ ≤ P * t^(n+1) := by
  rw [← Nat.cast_add_one,scaledCoeff,zpow_natCast,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg h.tpos.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.coeff_le n).1 (pow_nonneg h.tpos.le _)

theorem neg_scaled (n : ℕ) :
    ‖scaledCoeff L t (-((n : ℤ)+1))‖ ≤ S * (r/t)^(n+1) := by
  rw [← Nat.cast_add_one,scaledCoeff,zpow_neg,zpow_natCast,norm_mul,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg h.tpos.le,mul_comm,← div_eq_mul_inv,div_pow,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.coeff_le n).2 (pow_nonneg h.tpos.le _)

theorem abs_scaled : Summable (fun k : ℤ ↦ ‖scaledCoeff L t k‖) := by
  have ht := h.tpos
  have hr := h.hr
  apply Summable.of_add_one_of_neg_add_one
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h.pos_scaled ?_
    exact (summable_nat_add_iff 1).mpr
      ((summable_geometric_of_lt_one ht.le h.ht).mul_left P)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h.neg_scaled ?_
    exact (summable_nat_add_iff 1).mpr
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht).mpr h.hrt)).mul_left S)

def series (h : LiftControl L r J t P S E) : Modes ℤ where
  freq := id
  val := scaledCoeff L t
  absSum := h.abs_scaled

omit h in
private theorem phase (k : ℤ) (θ : ℝ) :
    fourier k (θ : AddCircle (2 * Real.pi)) = Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
  rw [fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem eval_series {u : ℂ} (hu : ‖u‖ = 1) :
    h.series.eval u = L ((t : ℂ)*u) := by
  have htrace : Continuous (circularTrace L t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : ‖(t : ℂ) * fourier 1 x‖ ∈ Ioo r 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.tpos.le,
        fourier_apply,Circle.norm_coe,mul_one]
      exact ⟨h.hrt,h.ht⟩
    have hd : Continuous (fun y : AddCircle (2 * Real.pi) ↦ (t : ℂ) * fourier 1 y) :=
      continuous_const.mul (map_continuous (fourier 1))
    exact (h.holo _ hx).continuousAt.comp (f := fun y ↦ (t : ℂ) * fourier 1 y) hd.continuousAt
  let F : C(AddCircle (2 * Real.pi),ℂ) := ⟨circularTrace L t,htrace⟩
  have hF : fourierCoeff F = scaledCoeff L t := by
    ext1 k
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.tpos.ne'
    rw [scaledCoeff,circularLaurentCoeff,zpow_neg,← mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero _ hne),one_mul]
    rfl
  have hsum : Summable (fourierCoeff F) := by rw [hF]; exact h.abs_scaled.of_norm
  have hp := has_pointwise_sum_fourier_series_of_summable (f := F) hsum (u.arg : AddCircle (2*Real.pi))
  have harg : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  rw [hF] at hp
  change HasSum _ (circularTrace L t (u.arg : AddCircle (2*Real.pi))) at hp
  simp only [smul_eq_mul,circularTrace,phase,harg,zpow_one] at hp
  exact hp.tsum_eq

theorem dproj_series_le {R : ℝ} {z : ℂ} (b : ℂ)
    (hz : ‖z‖ ≤ R) (hRt : 2*R < t) :
    ‖(h.series.scale b).dproj t z‖ ≤ ‖b‖ * P / (1-R)^2 := by
  have hR : R < 1 := by linarith [h.ht,h.tpos]
  have hh := linearLiftDerivativeBound (c := fun n ↦ circularLaurentCoeff L t ↑(n+1 : ℕ))
    (b := b) hz hR (fun n ↦ (h.coeff_le n).1)
  let v (k : ℤ) := b * scaledCoeff L t k * projectedMonomialDeriv t k z
  have hs : Summable v := (h.series.scale b).summable_dproj h.tpos (by linarith)
  have hpn (n : ℕ) : v ((n : ℤ)+1) =
      b * circularLaurentCoeff L t ↑(n+1 : ℕ) * (n+1 : ℕ) * z ^ n := by
    have ht' := Complex.ofReal_ne_zero.mpr h.tpos.ne'
    dsimp only [v]
    rw [scaledCoeff,← Nat.cast_add_one,zpow_natCast,projectedMonomialDeriv,
      ite_eq_left (by omega),Int.toNat_natCast,Nat.add_sub_cancel,div_pow,pow_succ]
    field_simp
  have hneg (n : ℕ) : v (-((n : ℤ)+1)) = 0 := by
    simp [v,projectedMonomialDeriv]
  have h0 : v 0 = 0 := by simp [v,projectedMonomialDeriv]
  have hpos : Summable (fun n : ℕ ↦ v ((n:ℤ)+1)) := by simpa only [hpn] using hh.1
  have hnn : Summable (fun n : ℕ ↦ v (-((n:ℤ)+1))) := by simp only [hneg]; exact summable_zero
  change ‖∑' k, v k‖ ≤ _
  rw [tsum_of_add_one_of_neg_add_one hpos hnn]
  simpa only [h0,hneg,hpn,tsum_zero,add_zero] using hh.2

end LiftControl
end Goldberg.Annular
