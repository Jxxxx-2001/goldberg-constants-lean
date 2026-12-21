import Goldberg.ModeSumError
import Goldberg.LambdaLogDeriv
import Goldberg.NodeCuspDefect
import Goldberg.ModeSumTheta
import Goldberg.NodeJacobi

/-! The Jacobi logarithmic derivative identity follows from the two small
weight obstruction spaces, with no Fourier divisor-sum reindexing. -/
noncomputable section
namespace Goldberg.Annular
open LambdaError Node Outer UpperHalfPlane

theorem lambdaTheta : LambdaTheta := by
  obtain ⟨hR,hQ⟩ := limits lambda_log_deriv_limit
  exact LambdaError.identity (cusp_defect holo_R holo_Q translate invert hR hQ)

theorem shifted_Z {p : ℕ} {L M : C(ℍ,ℂ)} {x : ℂ}
    (hp : 1 < p) (hL : LambdaLog true L) (hM : LambdaLog false M)
    (hx : x ∈ band (innerRadius (K p))) :
    shifted 1 (Z p M) (Complex.exp x) = -multiplier p x * halfTheta (τ p x)^4 := by
  rw [shifted_sub hp hL hM hx,lambdaTheta.shifted_Y hp hL hx,
    lambdaTheta.shifted_ZY hp hL hM hx,jacobi_identity (τ_im hp hx)]
  ring

end Goldberg.Annular
