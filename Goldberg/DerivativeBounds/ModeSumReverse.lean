import Goldberg.DerivativeBounds.ModeSumModels
import Goldberg.DerivativeBounds.ModeSumLaurent

/-! Reversal of the two normalized Laurent envelopes under w ↦ J/w.
The additive constant and a unit multiplier are both allowed. -/
noncomputable section
namespace Goldberg.Annular
open AddCircle MeasureTheory Set
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {J : ℝ} {Φ : ℂ → ℂ}

theorem inv_mem (hj : 0 < J) {w : ℂ} (hw : ‖w‖ ∈ Ioo J 1) :
    ‖(J:ℂ)/w‖ ∈ Ioo J 1 := by
  have hw₀ := hj.trans hw.1
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hj.le,mem_Ioo,
    lt_div_iff₀ hw₀,div_lt_one hw₀]
  exact ⟨(mul_lt_mul_of_pos_left hw.2 hj).trans_eq (mul_one _),hw.1⟩

theorem HolAnn.reverse (hp : HolAnn J Φ) (hj : 0 < J) (c d : ℂ) :
    HolAnn J (fun w => c + d * Φ ((J:ℂ)/w)) := by
  intro w hw
  have hn : w ≠ 0 := norm_pos_iff.mp (hj.trans hw.1)
  have hd : DifferentiableAt ℂ (fun z : ℂ => (J:ℂ)/z) w :=
    (differentiableAt_const (J:ℂ)).div differentiableAt_id hn
  exact (((hp _ (inv_mem hj hw)).comp w hd).const_mul d).const_add c

private theorem neg_phase (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    fourier k (-x) = fourier (-k) x := by
  rw [fourier_apply,fourier_apply,smul_neg,neg_smul]

private theorem middle (hj : 0 < J) (x : AddCircle (2*Real.pi)) :
    (J:ℂ)/((Real.sqrt J:ℂ) * fourier 1 x) = (Real.sqrt J:ℂ) * fourier 1 (-x) := by
  have h₁ : (Real.sqrt J : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos_of_pos hj).ne'
  have h₂ : fourier 1 x ≠ 0 := norm_ne_zero_iff.mp (by
    rw [fourier_apply,Circle.norm_coe]; exact one_ne_zero)
  rw [div_eq_iff (mul_ne_zero h₁ h₂),neg_phase,mul_mul_mul_comm,← fourier_add,
    neg_add_cancel,fourier_zero,mul_one,← sq,← Complex.ofReal_pow,Real.sq_sqrt hj.le]

private theorem neg_coeff (F : AddCircle (2*Real.pi) → ℂ) (k : ℤ) :
    fourierCoeff (fun x => F (-x)) k = fourierCoeff F (-k) := by
  rw [fourierCoeff,fourierCoeff,neg_neg]
  simpa only [neg_phase] using
    (integral_neg_eq_self (fun x => fourier k x • F x) haarAddCircle)

theorem HolAnn.trace_cont (hp : HolAnn J Φ) (hj : 0 < J) {t : ℝ} (ht : t ∈ Ioo J 1) :
    Continuous (circularTrace Φ t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : ‖(t : ℂ) * fourier 1 x‖ ∈ Ioo J 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hj.trans ht.1).le,
      fourier_apply,Circle.norm_coe,mul_one]
    exact ht
  have hd : Continuous (fun y : AddCircle (2 * Real.pi) ↦ (t : ℂ) * fourier 1 y) :=
    continuous_const.mul (map_continuous (fourier 1))
  exact (hp _ hx).continuousAt.comp (f := fun y ↦ (t : ℂ) * fourier 1 y) hd.continuousAt

theorem phiCoeff_middle (Φ : ℂ → ℂ) (hj : 0 < J) (p : Bool) (j : ℕ) :
    phiCoeff Φ J p j = fourierCoeff (circularTrace Φ (Real.sqrt J)) (signedIndex p j) /
      (Real.sqrt J:ℂ)^j := by
  cases p
  · simp only [phiCoeff,circularLaurentCoeff,signedIndex,Bool.false_eq_true,ite_false,
      neg_neg,zpow_natCast]
    have h : (J:ℂ)^j = (Real.sqrt J:ℂ)^j * (Real.sqrt J:ℂ)^j := by
      rw [← mul_pow,← sq,← Complex.ofReal_pow (Real.sqrt J) 2,Real.sq_sqrt hj.le]
    have h₁ : (Real.sqrt J : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos_of_pos hj).ne'
    rw [h,mul_div_mul_left _ _ (pow_ne_zero _ h₁)]
  · simp only [phiCoeff,circularLaurentCoeff,signedIndex,ite_true,inv_one,one_mul,zpow_neg,
      zpow_natCast,div_eq_mul_inv,mul_comm]

theorem phiCoeff_reverse (hp : HolAnn J Φ) (hj : 0 < J) (hj' : J < 1)
    (c d : ℂ) (p : Bool) {j : ℕ} (h : 0 < j) :
    phiCoeff (fun w => c + d * Φ ((J:ℂ)/w)) J p j =
      d * phiCoeff Φ J (!p) j := by
  let F := circularTrace Φ (Real.sqrt J)
  have hc : Continuous F := hp.trace_cont hj (sqrt_mem hj hj')
  have hi : Integrable (fun x => d * F (-x)) haarAddCircle :=
    (continuous_const.mul (hc.comp continuous_neg)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : circularTrace (fun w => c + d * Φ ((J:ℂ)/w)) (Real.sqrt J) =
      ((fun _ => c) + fun x => d * F (-x)) := by
    funext x
    simp only [Pi.add_apply,F,circularTrace,middle hj]
  have hk : signedIndex p j ≠ 0 := by cases p <;> simp [signedIndex,h.ne']
  have hk' : signedIndex (!p) j = -signedIndex p j := by cases p <;> simp [signedIndex]
  rw [phiCoeff_middle _ hj,phiCoeff_middle _ hj,he,
    fourierCoeff.add (integrable_const c) hi,Pi.add_apply,fourierCoeff_const,
    Pi.single_eq_of_ne hk,zero_add,fourierCoeff.const_mul (fun x => F (-x)) d,neg_coeff,
    hk',mul_div_assoc]

theorem Envelope.reverse {U C a b c d : ℝ} (he : Envelope Φ J U C a b c d)
    (hp : HolAnn J Φ) (hj : 0 < J) (hj' : J < 1)
    (e s : ℂ) (hs : ‖s‖ = 1) :
    Envelope (fun w => e + s * Φ ((J:ℂ)/w)) J U C c d a b := by
  intro j h
  rw [phiCoeff_reverse hp hj hj' _ _ _ h,phiCoeff_reverse hp hj hj' _ _ _ h,
    norm_mul,norm_mul,hs,one_mul,one_mul]
  exact ⟨(he j h).2,(he j h).1⟩

end Goldberg.Annular
