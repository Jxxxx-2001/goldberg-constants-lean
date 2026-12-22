import Goldberg.DerivativeBounds.ModeSumChart
import Goldberg.Definitions.BandConstants
import Goldberg.DerivativeBounds.CoreRealExp

/-! The angle at the outer coefficient circle of radius 0.7. -/
noncomputable section
namespace Goldberg.Node
open Annular Real

def gamma (p : ℕ) := - arcosh (K p) * log 0.7 / π

end Goldberg.Node
