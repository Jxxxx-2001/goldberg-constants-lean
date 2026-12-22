import Goldberg.DerivativeBounds.ModeSumData
import Goldberg.DerivativeBounds.ModeSumLift

/-! Absolute Laurent reconstruction for the covering logarithm. No boundary
extension is required at either end of the annulus. -/
noncomputable section
namespace Goldberg.Annular
open AddCircle MeasureTheory Set
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {Φ : ℂ → ℂ} {J t ρ : ℝ}

theorem scaledCoeff_eq_fourier (Φ : ℂ → ℂ) (ht : 0 < t) (k : ℤ) :
    scaledCoeff Φ t k = fourierCoeff (circularTrace Φ t) k := by
  have hne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [scaledCoeff,circularLaurentCoeff,zpow_neg,← mul_assoc,
    mul_inv_cancel₀ (zpow_ne_zero _ hne),one_mul]

theorem scaledCoeff_bound (Φ : ℂ → ℂ) (ht : 0 < t) (k : ℤ) :
    ‖scaledCoeff Φ t k‖ ≤ ∫ x, ‖circularTrace Φ t x‖ ∂haarAddCircle := by
  rw [scaledCoeff_eq_fourier Φ ht, fourierCoeff]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul,fourier_apply,Circle.norm_coe,one_mul]

theorem scaledCoeff_change (hj : 0 < J) (ht : t ∈ Ioo J 1) (hρ : ρ ∈ Ioo J 1)
    (hΦ : ∀ z : ℂ, ‖z‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ z) (k : ℤ) :
    scaledCoeff Φ t k = ((t:ℂ)/(ρ:ℂ))^k * scaledCoeff Φ ρ k := by
  have hne := Complex.ofReal_ne_zero.mpr (hj.trans hρ.1).ne'
  rw [scaledCoeff,scaledCoeff,circularLaurentCoeff_radius_independent hj ht hρ hΦ,
    div_zpow,← mul_assoc,div_mul_cancel₀ _ (zpow_ne_zero _ hne)]

theorem scaledCoeff_summable (hj : 0 < J) (ht : t ∈ Ioo J 1)
    (hΦ : ∀ z : ℂ, ‖z‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ z) :
    Summable (fun k : ℤ ↦ ‖scaledCoeff Φ t k‖) := by
  have ht₀ := hj.trans ht.1
  apply Summable.of_add_one_of_neg_add_one
  · obtain ⟨s,hs,hs'⟩ := exists_between ht.2
    have hs₀ := ht₀.trans hs
    let M := ∫ x, ‖circularTrace Φ s x‖ ∂haarAddCircle
    have hg : Summable (fun n : ℕ ↦ (t/s)^(n+1) * M) :=
      (summable_nat_add_iff 1).mpr
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hs₀).mpr hs)).mul_right M)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ hg
    intro n
    rw [scaledCoeff_change hj ht ⟨ht.1.trans hs,hs'⟩ hΦ, norm_mul,norm_zpow,norm_div,
      Complex.norm_real,Real.norm_of_nonneg ht₀.le,Complex.norm_real,Real.norm_of_nonneg hs₀.le,
      ← Nat.cast_add_one,zpow_natCast]
    exact mul_le_mul_of_nonneg_left (scaledCoeff_bound Φ hs₀ _) (by positivity)
  · obtain ⟨s,hs,hs'⟩ := exists_between ht.1
    have hs₀ := hj.trans hs
    let M := ∫ x, ‖circularTrace Φ s x‖ ∂haarAddCircle
    have hg : Summable (fun n : ℕ ↦ (s/t)^(n+1) * M) :=
      (summable_nat_add_iff 1).mpr
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht₀).mpr hs')).mul_right M)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ hg
    intro n
    rw [scaledCoeff_change hj ht ⟨hs,hs'.trans ht.2⟩ hΦ,norm_mul,norm_zpow,norm_div,
      Complex.norm_real,Real.norm_of_nonneg ht₀.le,Complex.norm_real,Real.norm_of_nonneg hs₀.le,
      ← Nat.cast_add_one,zpow_neg,zpow_natCast,← inv_pow,inv_div]
    exact mul_le_mul_of_nonneg_left (scaledCoeff_bound Φ hs₀ _) (by positivity)

private theorem phase (k : ℤ) (θ : ℝ) :
    fourier k (θ : AddCircle (2 * Real.pi)) = Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
  rw [fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem laurent_sum (hj : 0 < J) (hρ : ρ ∈ Ioo J 1)
    (hΦ : ∀ z : ℂ, ‖z‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ z)
    {w : ℂ} (hw : ‖w‖ ∈ Ioo J 1) :
    HasSum (fun k : ℤ ↦ circularLaurentCoeff Φ ρ k * w ^ k) (Φ w) := by
  let t := ‖w‖
  have ht : t ∈ Ioo J 1 := hw
  have ht₀ := hj.trans ht.1
  have hc : Continuous (circularTrace Φ t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : ‖(t : ℂ) * fourier 1 x‖ ∈ Ioo J 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht₀.le,
        fourier_apply,Circle.norm_coe,mul_one]
      exact ht
    have hd : Continuous (fun y : AddCircle (2 * Real.pi) ↦ (t : ℂ) * fourier 1 y) :=
      continuous_const.mul (map_continuous (fourier 1))
    exact (hΦ _ hx).continuousAt.comp (f := fun y ↦ (t : ℂ) * fourier 1 y) hd.continuousAt
  let F : C(AddCircle (2 * Real.pi),ℂ) := ⟨circularTrace Φ t,hc⟩
  have he : fourierCoeff F = scaledCoeff Φ t :=
    funext fun i ↦ (scaledCoeff_eq_fourier Φ ht₀ i).symm
  have hs : Summable (fourierCoeff F) := by
    rw [he]
    exact (scaledCoeff_summable hj ht hΦ).of_norm
  have hp := has_pointwise_sum_fourier_series_of_summable (f := F) hs
    (w.arg : AddCircle (2*Real.pi))
  rw [he] at hp
  change HasSum _ (circularTrace Φ t (w.arg : AddCircle (2*Real.pi))) at hp
  have hw' : (t:ℂ) * Complex.exp ((w.arg:ℂ)*Complex.I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  simp only [smul_eq_mul,circularTrace,phase,zpow_one,hw'] at hp
  convert hp using 1
  funext k
  rw [scaledCoeff,circularLaurentCoeff_radius_independent hj ht hρ hΦ,
    mul_right_comm,← mul_zpow,hw',mul_comm]

theorem sqrt_mem {J : ℝ} (hj : 0 < J) (hj' : J < 1) : Real.sqrt J ∈ Ioo J 1 := by
  have hs := Real.sq_sqrt hj.le
  have hp := Real.sqrt_pos_of_pos hj
  constructor <;> nlinarith

theorem laurent_pair (hj : 0 < J)
    (hΦ : ∀ z : ℂ, ‖z‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ z)
    {w : ℂ} (hw : ‖w‖ ∈ Ioo J 1) :
    Φ w = circularLaurentCoeff Φ (Real.sqrt J) 0 +
      (∑' i : ℕ, phiCoeff Φ J true (i+1) * w^(i+1)) +
      (∑' i : ℕ, phiCoeff Φ J false (i+1) * ((J:ℂ)/w)^(i+1)) := by
  let l := circularLaurentCoeff Φ (Real.sqrt J)
  let v (k : ℤ) := l k * w^k
  have h : HasSum v (Φ w) := laurent_sum hj (sqrt_mem hj (hw.1.trans hw.2)) hΦ hw
  have hp : Summable (fun i : ℕ ↦ v ((i:ℤ)+1)) :=
    h.summable.comp_injective (show Function.Injective (fun i : ℕ ↦ ((i:ℤ)+1)) by
      intro i j he; dsimp at he; omega)
  have hn : Summable (fun i : ℕ ↦ v (-((i:ℤ)+1))) :=
    h.summable.comp_injective (show Function.Injective (fun i : ℕ ↦ -((i:ℤ)+1)) by
      intro i j he; dsimp at he; omega)
  have ep (i : ℕ) : v ((i:ℤ)+1) = phiCoeff Φ J true (i+1) * w^(i+1) := by
    simp only [v,l,phiCoeff,signedIndex,ite_true,div_one,← Nat.cast_add_one,zpow_natCast]
  have en (i : ℕ) : v (-((i:ℤ)+1)) = phiCoeff Φ J false (i+1) * ((J:ℂ)/w)^(i+1) := by
    have hJ := Complex.ofReal_ne_zero.mpr hj.ne'
    simp only [v,l,phiCoeff,signedIndex,Bool.false_eq_true,ite_false,
      ← Nat.cast_add_one,zpow_neg,zpow_natCast,div_pow]
    rw [div_eq_mul_inv ((J:ℂ)^(i+1)),← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hJ)]
  rw [← h.tsum_eq,tsum_of_add_one_of_neg_add_one hp hn,add_comm _ (v 0)]
  simp only [ep,en,show v 0 = l 0 by simp [v],l]

end Goldberg.Annular
