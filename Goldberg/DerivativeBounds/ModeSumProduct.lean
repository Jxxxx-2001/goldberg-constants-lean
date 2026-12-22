import Goldberg.DerivativeBounds.ModeSumExp

/-! Each signed power of z exp L(z) has absolutely summable coefficients
with a computable mass and projected derivative bound. -/
noncomputable section
namespace Goldberg.Annular
open PowerSeries

namespace ExpControl
variable {x y v w : ℝ} {A B : PowerSeries ℂ} (ha : ExpControl A x y) (hb : ExpControl B v w)

def product (ha : ExpControl A x y) (hb : ExpControl B v w) (k : ℤ) : Modes (ℕ × ℕ) where
  freq i := k + (i.1:ℤ) - i.2
  val i := exponentialCoeffs A i.1 * exponentialCoeffs B i.2
  absSum := by
    simpa only [norm_mul] using
      (summable_mul_of_summable_norm ha.mass.1 hb.mass.1).norm

theorem mass_product (k : ℤ) :
    (ha.product hb k).mass ≤ Real.exp (x*y/(1-y)) * Real.exp (v*w/(1-w)) := by
  have ha' := ha.mass
  have hb' := hb.mass
  have hs : Summable (fun i : ℕ × ℕ ↦ ‖exponentialCoeffs A i.1‖ * ‖exponentialCoeffs B i.2‖) := by
    simpa only [product,norm_mul] using (ha.product hb k).absSum
  simp only [Modes.mass,product,norm_mul]
  rw [← ha'.1.tsum_mul_tsum hb'.1 hs]
  exact mul_le_mul ha'.2 hb'.2 (tsum_nonneg fun _ ↦ norm_nonneg _) (Real.exp_pos _).le

private theorem shifted_mul {u v w : ℂ} (hu : u ≠ 0) (k : ℤ) (a b : ℕ → ℂ)
    (hp : HasSum (fun n ↦ a n * u^n) v) (hq : HasSum (fun n ↦ b n * (u⁻¹)^n) w) :
    (∑' i : ℕ × ℕ, a i.1 * b i.2 * u^(k + (i.1:ℤ) - i.2)) = u^k * (v*w) := by
  have hp' : Summable (fun n : ℕ ↦ ‖a n * u^n‖) := hp.summable.norm
  have hq' : Summable (fun n : ℕ ↦ ‖b n * (u⁻¹)^n‖) := hq.summable.norm
  have h := tsum_mul_tsum_of_summable_norm (f := fun n : ℕ ↦ a n * u^n)
    (g := fun n : ℕ ↦ b n * (u⁻¹)^n) hp' hq'
  rw [← hp.tsum_eq,← hq.tsum_eq,h,← tsum_mul_left]
  apply tsum_congr
  rintro ⟨i,j⟩
  change a i * b j * u ^ (k + (i:ℤ) - j) = u ^ k * (a i * u ^ i * (b j * (u⁻¹) ^ j))
  rw [zpow_sub₀ hu,zpow_add₀ hu,zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]
  ring

theorem eval_product (k : ℤ) {u : ℂ} (hu : ‖u‖ = 1) :
    (ha.product hb k).eval u =
      u ^ k * Complex.exp ((∑' n, coeff n A * u ^ n) + (∑' n, coeff n B * (u⁻¹) ^ n)) := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [Complex.exp_add]
  exact shifted_mul hu₀ k (exponentialCoeffs A) (exponentialCoeffs B)
    (ha.exp_sum hu) (hb.exp_sum (by rw [norm_inv,hu,inv_one]))

end ExpControl

theorem signed_norm (pos : Bool) (j : ℕ) :
    ‖(signedIndex pos j : ℂ)‖ = (j:ℝ) := by
  cases pos <;> simp [signedIndex]

namespace LiftControl
variable {L : ℂ → ℂ} {r J t P S E : ℝ} (h : LiftControl L r J t P S E)

def single (h : LiftControl L r J t P S E) (pos : Bool) (j : ℕ) (c : ℂ) :
    Modes (ℕ × ℕ) :=
  (((h.exp_pos (signed_norm pos j)).product (h.exp_neg (signed_norm pos j))
    (signedIndex pos j)).scale c)

theorem mass_single (pos : Bool) (j : ℕ) (c : ℂ) :
    (h.single pos j c).mass ≤ ‖c‖ * E^j := by
  have m := (h.exp_pos (signed_norm pos j)).mass_product (h.exp_neg (signed_norm pos j))
    (signedIndex pos j)
  unfold single
  simp only [Modes.mass,Modes.scale,norm_mul,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (m.trans (h.exp_control j)) (norm_nonneg _)

theorem eval_single (pos : Bool) (j : ℕ) (c : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    (h.single pos j c).eval u =
      c * (u ^ signedIndex pos j *
        Complex.exp ((signedIndex pos j : ℂ) * (L ((t:ℂ)*u) - circularLaurentCoeff L t 0))) := by
  rw [single,Modes.eval_scale,ExpControl.eval_product _ _ _ hu,h.exp_split (signed_norm pos j) hu]

theorem dproj_single (pos : Bool) (j : ℕ) (c z : ℂ) (hz : ‖z‖ < t/2) :
    (h.single pos j c).dproj t z =
      deriv (liftMode (circularLaurentCoeff L t) t (signedIndex pos j) c) z := by
  let X := h.single pos j c
  have hd := hasDerivAt_projectedSeries X.freq X.val X.absSum h.tpos hz
  have hfun : (fun w ↦ ∑' i, X.val i * projectedMonomial t (X.freq i) w)
      = liftMode (circularLaurentCoeff L t) t (signedIndex pos j) c := by
    funext w
    simp only [X,single,Modes.scale,ExpControl.product,liftMode,projectedMode,mul_assoc]
  rw [hfun] at hd
  exact hd.deriv.symm

theorem dproj_single_le {R amp : ℝ} {z c : ℂ} (pos : Bool) (j D : ℕ)
    (hz : ‖z‖ ≤ R) (hRt : 2*R < t) (hc : ‖c‖ ≤ amp) :
    ‖(h.single pos j c).dproj t z‖ ≤ amp * (E^j - modeLoss r R P S t j D pos)/t := by
  rw [h.dproj_single pos j c z (by linarith), ← div_mul_eq_mul_div]
  exact (liftMode_derivative_le D h.hr h.hrt h.ht ⟨h.hrt,h.ht⟩ h.hJ h.holo h.maps h.boundP
    h.boundS h.boundE (signed_norm pos j) hc hz hRt).2

end LiftControl
end Goldberg.Annular
