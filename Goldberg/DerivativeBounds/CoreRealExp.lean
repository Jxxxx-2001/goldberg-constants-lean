import Goldberg.DerivativeBounds.Core
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The rational Horner polynomial in the certificate is the Taylor
polynomial of degree twelve. The complex exponential tail bound is valid
throughout the required real interval [0,2]. -/
noncomputable section
namespace Goldberg.Cert

set_option maxHeartbeats 1000000 in
theorem partialExp_cast (x : ℚ) :
    (partialExp x : ℝ) = ∑ i ∈ Finset.range 13, (x : ℝ)^i / (i.factorial : ℝ) := by
  norm_num [partialExp,List.range_succ,List.foldr_append,Finset.sum_range_succ,Nat.factorial]
  ring

theorem partialExp_lower (x : ℚ) (hx : 0 ≤ x) :
    (partialExp x : ℝ) ≤ Real.exp (x : ℝ) := by
  rw [partialExp_cast]
  exact Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr hx) 13

theorem exp_upper_real (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    Real.exp x ≤ (∑ i ∈ Finset.range 13, x^i / (i.factorial : ℝ)) + 2*x^13/6227020800 := by
  have hnorm : ‖(x : ℂ)‖ = x := by simp [Real.norm_eq_abs,abs_of_nonneg hx]
  have he := Complex.exp_bound' (x := (x : ℂ)) (n := 13)
    (by rw [hnorm]; norm_num; linarith)
  have hcast : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 13, (x : ℂ)^m / (m.factorial : ℂ) =
      ((Real.exp x - ∑ m ∈ Finset.range 13, x^m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast,Complex.norm_real,Real.norm_eq_abs,hnorm] at he
  have hh := (abs_le.mp he).2
  norm_num [Nat.factorial] at hh
  linarith

theorem partialExp_upper (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    Real.exp (x:ℝ) ≤ ((partialExp x + 2*x^13/6227020800 : ℚ) : ℝ) := by
  push_cast
  rw [partialExp_cast]
  exact exp_upper_real _ (Rat.cast_nonneg.mpr hx) (by exact_mod_cast hx')

end Goldberg.Cert
