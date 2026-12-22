import Goldberg.DerivativeBounds.NodeCenters
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact rational evaluation of the degree-twelve exponential polynomial
at two scaled centers, with a second, short powering step. -/
noncomputable section
namespace Goldberg.Node
open Complex

def ua : ℂ := ⟨-0.663060259375,0.304169991375⟩
def ub : ℂ := ⟨-0.299739988,0.521320257375⟩
def wa : ℂ := ⟨0.491618937729,0.154324686165⟩
def wb : ℂ := ⟨0.642576772433,0.369042270025⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def exp12 (z : ℂ) := ∑ i ∈ Finset.range 13, z^i / (i.factorial : ℂ)

private theorem horner12 (z : ℂ) : exp12 z =
    (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * (1 + z * ((12:ℝ)⁻¹ : ℝ)) * ((11:ℝ)⁻¹ : ℝ)) * ((10:ℝ)⁻¹ : ℝ)) * ((9:ℝ)⁻¹ : ℝ)) * ((8:ℝ)⁻¹ : ℝ)) * ((7:ℝ)⁻¹ : ℝ)) * ((6:ℝ)⁻¹ : ℝ)) * ((5:ℝ)⁻¹ : ℝ)) * ((4:ℝ)⁻¹ : ℝ)) * ((3:ℝ)⁻¹ : ℝ)) * ((2:ℝ)⁻¹ : ℝ))) := by
  norm_num [exp12,Finset.sum_range_succ,Nat.factorial]
  ring

private theorem p8 (x : ℂ) : x^8 = x^4*x^4 := by ring
private theorem p4 (x : ℂ) : x^4 = (x*x)*(x*x) := by ring

theorem exp12_a : ‖exp12 ua - wa‖ ≤ 0.0000000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [horner12]
  norm_num [ua,wa,mul_re,mul_im]

theorem wa_power : ‖wa ^ 8 - qa‖ ≤ 0.0000000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [wa,qa,p8,p4,mul_re,mul_im]

theorem exp12_b : ‖exp12 ub - wb‖ ≤ 0.0000000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [horner12]
  norm_num [ub,wb,mul_re,mul_im]

theorem wb_power : ‖wb ^ 8 - qb‖ ≤ 0.0000000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [wb,qb,p8,p4,mul_re,mul_im]

end Goldberg.Node
