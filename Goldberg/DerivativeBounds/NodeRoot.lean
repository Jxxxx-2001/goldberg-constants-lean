import Goldberg.DerivativeBounds.NodeStatement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Algebraic fifth root and explicit enclosures at the two nonconjugate nodes. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped ComplexConjugate
def x₅ : ℝ := (Real.sqrt 5 - 1)/4
def y₅ : ℝ := Real.sqrt (1-x₅^2)
def ζ₅ : ℂ := ⟨x₅,y₅⟩

theorem x₅_bounds : 0.3090169 ≤ x₅ ∧ x₅ ≤ 0.3090171 := by
  have hl : (2.2360676:ℝ) ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt 5 ≤ (2.2360684:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold x₅
  constructor <;> linarith

theorem x₅_id : 4*x₅^2+2*x₅ = 1 := by
  unfold x₅
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem y₅_bounds : 0.951056 ≤ y₅ ∧ y₅ ≤ 0.951057 := by
  obtain ⟨hl,hu⟩ := x₅_bounds
  unfold y₅
  constructor
  · exact (Real.le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩

theorem ζ₅_norm : ‖ζ₅‖ = 1 := by
  obtain ⟨hl,hu⟩ := x₅_bounds
  have hs : ‖ζ₅‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change x₅*x₅+y₅*y₅=1
    rw [← sq y₅,y₅, Real.sq_sqrt (by nlinarith)]
    ring
  nlinarith [norm_nonneg ζ₅]

theorem ζ₅_ne : ζ₅ ≠ 1 := by
  intro h
  have he : x₅ = 1 := congrArg Complex.re h
  linarith [x₅_bounds.2]

private theorem ζ₅_sq : ζ₅^2 = (2*x₅:ℂ)*ζ₅-1 := by
  have h1 : (2*x₅:ℂ) = ζ₅ + conj ζ₅ := by
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rfl
  have h2 : ζ₅ * conj ζ₅ = 1 := by rw [Complex.mul_conj',ζ₅_norm]; norm_num
  rw [h1,add_mul,mul_comm (conj ζ₅),h2]
  ring

theorem ζ₅_pow : ζ₅^5 = 1 := by
  let u : ℂ := 2*x₅
  have hu : u^2 + u = 1 := by
    have hx := congrArg Complex.ofReal x₅_id
    push_cast at hx
    unfold u
    linear_combination hx
  have h3 : ζ₅^3 = -u*ζ₅-u := by
    rw [pow_succ,ζ₅_sq]
    change (u*ζ₅-1)*ζ₅ = _
    unfold u at *
    linear_combination (2*(x₅:ℂ)) * ζ₅_sq + ζ₅ * hu
  have h4 : ζ₅^4 = u-ζ₅ := by
    rw [pow_succ,h3]
    unfold u at *
    linear_combination -(2*(x₅:ℂ)) * ζ₅_sq - ζ₅ * hu
  rw [pow_succ,h4]
  unfold u
  linear_combination -ζ₅_sq

def rootOne : ℂ := ⟨0.309017,0.951057⟩
def rootTwo : ℂ := ⟨-0.809017,0.587785⟩

theorem ζ₅_one : ‖ζ₅ - rootOne‖ ≤ 0.00001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  change |x₅-0.309017| + |y₅-0.951057| ≤ _
  obtain ⟨hl,hu⟩ := x₅_bounds
  obtain ⟨hl',hu'⟩ := y₅_bounds
  have h1 : |x₅-0.309017| ≤ 0.000001 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |y₅-0.951057| ≤ 0.000001 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem ζ₅_two : ‖ζ₅^2 - rootTwo‖ ≤ 0.00001 := by
  rw [ζ₅_sq]
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, one_re, one_im, mul_zero, zero_mul, sub_zero, add_zero]
  obtain ⟨hl,hu⟩ := x₅_bounds
  obtain ⟨hl',hu'⟩ := y₅_bounds
  change |2*x₅*x₅-1-(-0.809017)| + |2*x₅*y₅-0.587785| ≤ _
  have h1 : |2*x₅*x₅-1-(-0.809017)| ≤ 0.000001 := by
    rw [abs_le]
    constructor <;> nlinarith [x₅_id]
  have h2 : |2*x₅*y₅-0.587785| ≤ 0.000003 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul hl hl' (by norm_num) (by linarith),
      mul_le_mul hu hu' (by linarith) (by norm_num)]
  linarith
end Goldberg.Node
