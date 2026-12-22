import Goldberg.DerivativeBounds.NodeWeights

/-! Exact arithmetic for the three rows of the five-point recovery. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped ComplexConjugate

def D₁a : ℂ := ⟨2.674762,-2.959663⟩
def D₁b : ℂ := ⟨2.012481,-1.655592⟩
def D₃a : ℂ := ⟨-2.658700,2.652325⟩
def D₃b : ℂ := ⟨0.445900,1.168459⟩

structure Table (m : ℝ) (a b : ℂ) (x y z t : ℝ) : Prop where
  left : ‖a‖ ≤ 6
  right : ‖b‖ ≤ 6
  pos1 : |approx m a b (conj rootOne) (conj rootTwo)| + 0.000064 + 0.069 ≤ x*0.11617
  pos2 : |approx m a b (conj rootTwo) rootOne| + 0.000064 + 0.319 ≤ y*(2*0.11617^2)
  neg1 : |approx m a b rootOne rootTwo| + 0.000064 + 0.069 ≤ z*0.11617
  neg2 : |approx m a b rootTwo (conj rootOne)| + 0.000064 + 0.319 ≤ t*(2*0.11617^2)

theorem table1 : Table 3 D₁a D₁b 7 29 21 34 := by
  constructor
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [D₁a,D₃a]
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [D₁b,D₃b]
  all_goals norm_num [approx,rootOne,rootTwo,D₁a,D₃a,D₁b,D₃b,mul_re]

theorem table2 : Table 1 (D₁a+D₃a) (D₁b+D₃b) 10 28 6 20 := by
  constructor
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [D₁a,D₃a]
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [D₁b,D₃b]
  all_goals norm_num [approx,rootOne,rootTwo,D₁a,D₃a,D₁b,D₃b,mul_re]

theorem table3 : Table (-2) D₃a D₃b 4 13 26 26 := by
  constructor
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [D₁a,D₃a]
  · apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [D₁b,D₃b]
  all_goals norm_num [approx,rootOne,rootTwo,D₁a,D₃a,D₁b,D₃b,mul_re]

end Goldberg.Node
