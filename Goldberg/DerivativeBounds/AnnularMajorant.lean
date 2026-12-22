import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Goldberg.Annular

/-- Coefficients of the positive exponential majorant.
Index n+1 uses the binomial weights with upper index n. -/
noncomputable def geometricExpCoeff (x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * y ^ (n + 1) * (x ^ (k + 1) / ((k + 1).factorial : ℝ))

theorem geometricExpCoeff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ geometricExpCoeff x y n := by
  cases n with
  | zero => simp [geometricExpCoeff]
  | succ n =>
    rw [geometricExpCoeff]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Total mass of the positive exponential majorant at a geometric radius.
The binomial series gives the sum with k fixed, followed by the exponential
series in k. -/
theorem hasSum_geometricExpCoeff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy₁ : y < 1) :
    HasSum (geometricExpCoeff x y) (Real.exp (x * y / (1 - y))) := by
  let A (n k : ℕ) : ℝ :=
    (n.choose k : ℝ) * y ^ (n + 1) * (x ^ (k + 1) / ((k + 1).factorial : ℝ))
  let e := x * y / (1 - y)
  have hy' : ‖y‖ < 1 := by simpa only [Real.norm_of_nonneg hy] using hy₁
  have hA₀ (n k : ℕ) : 0 ≤ A n k := by dsimp [A]; positivity
  have hAz {n k : ℕ} (h : n < k) : A n k = 0 := by
    simp [A, Nat.choose_eq_zero_of_lt h]
  have hcol (k : ℕ) : HasSum (fun n ↦ A n k) (e ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    apply (hasSum_nat_add_iff' k).mp
    have hprefix : ∑ i ∈ Finset.range k, A i k = 0 :=
      Finset.sum_eq_zero fun _ hi ↦ hAz (Finset.mem_range.mp hi)
    rw [hprefix, sub_zero]
    have hs := (hasSum_choose_mul_geometric_of_norm_lt_one k hy').mul_left
      (x ^ (k + 1) * y ^ (k + 1) / ((k + 1).factorial : ℝ))
    convert hs using 1
    · funext n
      simp only [A, pow_add]
      ring
    · dsimp [e]
      rw [div_pow, mul_pow]
      ring
  have hrow (n : ℕ) : (∑' k, A n k) = geometricExpCoeff x y (n + 1) := by
    rw [geometricExpCoeff]
    exact tsum_eq_sum (fun k hk ↦ hAz (by
      rw [Finset.mem_range, not_lt] at hk
      omega))
  have hexp : HasSum (fun k : ℕ ↦ e ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp e - 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp e
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] using (hasSum_nat_add_iff' 1).mpr h
  have hprod : Summable (Function.uncurry (fun k n ↦ A n k)) :=
    (summable_prod_of_nonneg (fun i ↦ hA₀ i.2 i.1)).mpr
      ⟨fun k ↦ (hcol k).summable, by simpa only [fun k ↦ (hcol k).tsum_eq] using hexp.summable⟩
  have hsrows : Summable (fun n ↦ geometricExpCoeff x y (n + 1)) := by
    have h := ((summable_prod_of_nonneg (fun i ↦ hA₀ i.1 i.2)).mp hprod.prod_symm).2
    simpa only [hrow] using h
  have htotal : (∑' n, geometricExpCoeff x y (n + 1)) = Real.exp e - 1 := by
    simp_rw [← hrow]
    rw [hprod.tsum_comm]
    simpa only [fun k ↦ (hcol k).tsum_eq] using hexp.tsum_eq
  have hshift := htotal ▸ hsrows.hasSum
  convert hshift.zero_add using 1
  simp [geometricExpCoeff, e]

end Goldberg.Annular
