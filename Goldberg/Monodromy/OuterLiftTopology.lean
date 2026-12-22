import Goldberg.Monodromy.OuterLiftSource
import Goldberg.Definitions.HurwitzPeripheral

/-! The topological input to the punctured-map inclusion is independent of f. -/
noncomputable section
namespace Goldberg.Outer

theorem targetPower : TargetPower := by
  intro b c tail γ isZero n φ hc hr he hp
  exact peripheral_power tail γ isZero n φ hc hr he hp

theorem peripheral_of_source (h : SourcePeripheral) : PeripheralTrace :=
  peripheral_of_product (product_of_source targetPower h)

end Goldberg.Outer
