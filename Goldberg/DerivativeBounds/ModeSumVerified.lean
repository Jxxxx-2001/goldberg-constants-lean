import Goldberg.DerivativeBounds.ModeSumError
import Goldberg.Definitions.LambdaLogDeriv
import Goldberg.DerivativeBounds.NodeCuspDefect
import Goldberg.DerivativeBounds.ModeSumTheta
import Goldberg.DerivativeBounds.NodeJacobi

/-! The Jacobi logarithmic derivative identity follows from the two small
weight obstruction spaces, with no Fourier divisor-sum reindexing. -/
noncomputable section
namespace Goldberg.Annular
open LambdaError Node Outer UpperHalfPlane

theorem lambdaTheta : LambdaTheta := by
  obtain ⟨hR,hQ⟩ := limits lambda_log_deriv_limit
  exact LambdaError.identity (cusp_defect holo_R holo_Q translate invert hR hQ)

end Goldberg.Annular
