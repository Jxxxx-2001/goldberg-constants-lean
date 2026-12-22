import Goldberg.DerivativeBounds.NodeThetaSeries
import Goldberg.DerivativeBounds.NodeTable
import Goldberg.DerivativeBounds.NodeCenters

/-! Certified polynomial evaluations at the two rational nome centers. -/
noncomputable section
namespace Goldberg.Node
open Complex

private theorem p9 (x : ℂ) : x^9 = (x^4*x^4)*x := by ring
private theorem p4 (x : ℂ) : x^4 = (x*x)*(x*x) := by ring

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem center₁a :
    ‖Ta * approxTheta (-qa) ^ 4 - D₁a‖ ≤ 0.000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [approxTheta,p9,p4,Ta,qa,D₁a,mul_re,mul_im]

theorem center₃a :
    ‖-Ta * approxTheta (qa) ^ 4 - D₃a‖ ≤ 0.000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [approxTheta,p9,p4,Ta,qa,D₃a,mul_re,mul_im]

theorem center₁b :
    ‖Tb * approxTheta (-qb) ^ 4 - D₁b‖ ≤ 0.000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [approxTheta,p9,p4,Tb,qb,D₁b,mul_re,mul_im]

theorem center₃b :
    ‖-Tb * approxTheta (qb) ^ 4 - D₃b‖ ≤ 0.000001 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  norm_num [approxTheta,p9,p4,Tb,qb,D₃b,mul_re,mul_im]

end Goldberg.Node
