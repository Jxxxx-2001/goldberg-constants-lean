import Goldberg.DerivativeBounds.NodeSeries

/-! Extract the first two signed frequencies from the sample at i using
the inversion symmetry. The remaining contributions are odd and even tails. -/
noncomputable section
namespace Goldberg.Node
open Complex

private def alt (c : ℤ → ℝ) (n j : ℕ) := (-1:ℝ)^j * c ((2*j+n:ℕ):ℤ)

private theorem sample_I {c : ℤ → ℝ} (hc : Summable c)
    (hs : ∀ k : ℕ, c (-(k:ℤ)) = (-1:ℝ)^k * c k) :
    sample c I = (c 0:ℂ) +
      2 * (((∑' j, alt c 1 j : ℝ) : ℂ) * I - ((∑' j, alt c 2 j : ℝ) : ℂ)) := by
  let f := fun k : ℤ => (c k:ℂ) * I^k
  have hf : Summable f := summable_sample hc.abs norm_I
  have hneg (j : ℕ) : f (-(j:ℤ)) = f j := by
    dsimp [f]
    rw [hs, ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one,zpow_neg,zpow_natCast,
      ← inv_pow, mul_comm ((-1:ℂ)^j), mul_assoc, ← mul_pow]
    rw [show (-1:ℂ)*I⁻¹ = I by rw [← div_eq_mul_inv,div_eq_iff I_ne_zero,← sq,I_sq]]
  let a (j : ℕ) := f ((j:ℤ)+1)
  have hmain : sample c I = (c 0:ℂ) + 2 * ∑' j, a j := by
    change ∑' k, f k = _
    rw [tsum_split hf]
    have hs' : (fun j : ℕ => f (-((j:ℤ)+1))) = a := by
      funext j
      simpa only [Nat.cast_add,Nat.cast_one] using hneg (j+1)
    rw [hs']
    have hzero : f 0 = (c 0:ℂ) := by simp [f]
    rw [hzero]
    change _ + (∑' j, a j) + ∑' j, a j = _
    ring
  have ha : Summable a := hf.comp_injective (i := fun j : ℕ => (j:ℤ)+1)
    (by intro x y h; dsimp at h; omega)
  have he : Summable (fun j : ℕ => a (2*j)) :=
    ha.comp_injective (i := fun j : ℕ => 2*j) (by intro x y h; dsimp at h; omega)
  have ho : Summable (fun j : ℕ => a (2*j+1)) :=
    ha.comp_injective (i := fun j : ℕ => 2*j+1) (by intro x y h; dsimp at h; omega)
  have odd (j : ℕ) : a (2*j) = (alt c 1 j : ℂ)*I := by
    change (c _ : ℂ) * I^((↑(2*j:ℕ):ℤ)+1) = _
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast,pow_succ,pow_mul,I_sq]
    simp only [alt,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one]
    ring
  have even (j : ℕ) : a (2*j+1) = -(alt c 2 j : ℂ) := by
    change (c _ : ℂ) * I^((↑(2*j+1:ℕ):ℤ)+1) = _
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast,
      show 2*j+1+1 = 2*j+2 by omega,pow_add,pow_mul,I_sq]
    simp only [alt,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one]
    ring
  rw [hmain,← tsum_even_add_odd (f := a) he ho]
  simp_rw [odd,even,tsum_mul_right,tsum_neg,Complex.ofReal_tsum,sub_eq_add_neg]

private theorem tail {c : ℤ → ℝ} {w : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hc : ∀ k : ℤ, |c k| ≤ 59*w^k.natAbs) (n : ℕ) :
    |c n| ≤ |∑' j, alt c n j| + 59*w^(2+n)/(1-w^2) := by
  have ha (j : ℕ) : ‖alt c n j‖ ≤ 59*w^(2*j+n) := by
    have h := hc (2*j+n : ℕ)
    rw [Int.natAbs_natCast] at h
    simpa [alt,abs_mul,abs_pow] using h
  have hs : Summable (alt c n) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (pow_nonneg hw.le 2) (pow_lt_one₀ hw.le hw' (by decide : (2:ℕ) ≠ 0))).mul_left (59*w^n))
    intro j
    rw [← pow_mul,mul_assoc,← pow_add,add_comm]
    exact ha j
  have he (j : ℕ) : ‖alt c n (j+1)‖ ≤ 59*w^(2*j+(2+n)) := by
    rw [show 2*j+(2+n) = 2*(j+1)+n by omega]
    exact ha _
  have ht := geom_tail hw hw' 59 2 (2+n) (by decide) he
  have hz : alt c n 0 = c n := by simp [alt]
  rw [hs.tsum_eq_zero_add,hz]
  rw [Real.norm_eq_abs] at ht
  have hi := norm_sub_le (c n + ∑' j, alt c n (j+1)) (∑' j, alt c n (j+1))
  simp only [Real.norm_eq_abs, add_sub_cancel_right] at hi
  exact hi.trans (add_le_add le_rfl ht)

/-- Errors for the two-position low frequencies after a single evaluation. -/
theorem two_le {c : ℤ → ℝ} {w : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hc : ∀ k : ℤ, |c k| ≤ 59*w^k.natAbs)
    (hs : ∀ k : ℕ, c (-(k:ℤ)) = (-1:ℝ)^k * c k) :
    |c 1| ≤ |(sample c I).im|/2 + 59*w^3/(1-w^2) ∧
    |c 2| ≤ |(sample c I).re - c 0|/2 + 59*w^4/(1-w^2) := by
  rw [sample_I (summable_coeff hw hw' hc) hs]
  have h1 := tail hw hw' hc 1
  have h2 := tail hw hw' hc 2
  norm_num [Complex.mul_re,Complex.mul_im,abs_mul] at h1 h2 ⊢
  constructor <;> linarith

end Goldberg.Node
