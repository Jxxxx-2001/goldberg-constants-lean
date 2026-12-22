import Goldberg.DerivativeBounds.NodeAliases
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum

/-! Fifth-root sampling. Subtracting the discrete mean eliminates the node
at 1. The true mean is reinserted, with a separate error estimate. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped ComplexConjugate

variable {c : ℤ → ℝ} {ζ : ℂ}

private theorem fifth_filter (h5 : ζ^5 = 1) (hne : ζ ≠ 1) (k : ℤ) :
    ∑ j ∈ Finset.range 5, (ζ^k)^j = if 5 ∣ k then 5 else 0 := by
  classical
  have hprim : IsPrimitiveRoot ζ 5 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 5)
      ((Polynomial.mem_nthRootsFinset (by decide : 0 < 5) 1).mpr h5) hne
  have he : ζ^k = 1 ↔ 5 ∣ k := by simpa using hprim.zpow_eq_one_iff_dvd k
  by_cases h : 5 ∣ k
  · simp [h,he.mpr h]
  · rw [ite_eq_right h]
    apply mul_right_cancel₀ (sub_ne_zero.mpr (mt he.mp h))
    rw [geom_sum_mul,zero_mul,← zpow_natCast,← zpow_mul,mul_comm,
      zpow_mul,zpow_natCast,h5,one_zpow,sub_self]

theorem dft (hc : Summable c) (hζ : ‖ζ‖ = 1) (h5 : ζ^5 = 1) (hne : ζ ≠ 1) (n : ℤ) :
    ∑ j ∈ Finset.range 5, sample c (ζ^j) * (ζ^j)^(-n) = 5 * (aliases c n : ℂ) := by
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  let a := fun (j : ℕ) (k : ℤ) => ((c k:ℂ) * (ζ^j)^k) * (ζ^j)^(-n)
  have hs (j : ℕ) (_ : j ∈ Finset.range 5) : Summable (a j) :=
    (summable_sample hc.abs (by rw [norm_pow,hζ,one_pow] : ‖ζ^j‖ = 1)).mul_right _
  have he (j : ℕ) (k : ℤ) : a j k = (c k:ℂ) * (ζ^(k-n))^j := by
    dsimp [a]
    rw [mul_assoc,← zpow_add₀ (pow_ne_zero j hz),← sub_eq_add_neg,
      ← zpow_natCast,← zpow_mul,mul_comm (j:ℤ) (k-n),zpow_mul,zpow_natCast]
  rw [← aliases_eq,Complex.ofReal_tsum,← tsum_mul_left]
  unfold sample
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (f := a) hs]
  apply tsum_congr
  intro k
  simp_rw [he,← Finset.mul_sum, fifth_filter h5 hne]
  by_cases h : 5 ∣ k-n <;> simp [h,mul_comm]

theorem recover_identity (hc : Summable c) (hζ : ‖ζ‖ = 1) (h5 : ζ^5 = 1) (hne : ζ ≠ 1)
    (n : ℤ) : recover c ζ n = c 0 + (aliases c n - aliases c 0) := by
  let G := fun z : ℂ => sample c z * (z^(-n)-1)
  have hG (z : ℂ) : G (conj z) = conj (G z) := by
    unfold G
    rw [map_mul,map_sub,map_zpow₀,map_one,sample_conj]
  have hg : G 1 = 0 := by simp [G]
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have h3 : ζ^3 = conj (ζ^2) := by
    rw [conj_unit (by rw [norm_pow,hζ,one_pow] : ‖ζ^2‖ = 1)]
    apply mul_right_cancel₀ (pow_ne_zero 2 hz)
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hz), ← pow_add]
    exact h5
  have h4 : ζ^4 = conj ζ := by
    rw [conj_unit hζ]
    apply mul_right_cancel₀ hz
    rw [inv_mul_cancel₀ hz,← pow_succ]
    exact h5
  have hs : (∑ j ∈ Finset.range 5, G (ζ^j)) =
      5 * (aliases c n : ℂ) - 5 * (aliases c 0 : ℂ) := by
    rw [← dft hc hζ h5 hne,← dft hc hζ h5 hne,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [G,mul_sub]
  norm_num [Finset.sum_range_succ,hg,h3,h4,hG] at hs
  rw [← map_pow,hG] at hs
  have hr := congrArg Complex.re hs
  norm_num [Complex.mul_re] at hr
  change c 0 + (2/5)*((G ζ).re + (G (ζ^2)).re) = _
  linarith

theorem recover_le {w : ℝ} {n : ℤ} (hw : 0 < w) (hw' : w < 1)
    (hc : ∀ k : ℤ, |c k| ≤ 66*w^k.natAbs)
    (hζ : ‖ζ‖ = 1) (h5 : ζ^5 = 1) (hne : ζ ≠ 1) (_hn : n ≠ 0) (hn' : n.natAbs ≤ 2) :
    |recover c ζ n - c n| ≤ error w n := by
  rw [recover_identity (summable_coeff hw hw' hc) hζ h5 hne,
    show c 0 + (aliases c n - aliases c 0) - c n =
      (aliases c n - c n) - (aliases c 0 - c 0) by ring]
  have ht := aliases_le hw hw' hc hn'
  have hu := aliases_le hw hw' hc (by decide : (0:ℤ).natAbs ≤ 2)
  have he := norm_sub_le (aliases c n - c n) (aliases c 0 - c 0)
  simp only [Real.norm_eq_abs] at he
  refine (he.trans (add_le_add ht hu)).trans_eq ?_
  norm_num [error]
  ring

end Goldberg.Node
