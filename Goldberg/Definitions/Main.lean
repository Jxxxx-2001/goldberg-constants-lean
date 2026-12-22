import Goldberg.Minimization.Coalescence
import Goldberg.Definitions.Profile
import Goldberg.Monodromy.TraceGeometry
import Goldberg.Monodromy.TwoPointInput
import Goldberg.Variation.SurgeryModel

noncomputable section
namespace Goldberg
open Set Words

/-- A concrete space and its substitution operators may be chosen locally. -/
def SeamConstruction : Prop :=
  ∀ {f : ℂ → ℂ} {a b s c : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    ‖c‖ < radius f → deriv f c = 0 → c ≠ a → c ≠ b → c ≠ s →
    ∀ d : ℂ × ℂ, ∃ (E : Type) (_iG : NormedAddCommGroup E) (_iN : NormedSpace ℝ E)
      (_iC : CompleteSpace E), Nonempty (Surgery.SeamModel E f c d)

theorem SeamConstruction.surgery (hm : SeamConstruction) : LocalSurgery := by
  intro f a b s c ht hab hr hc hd hca hcb hcs d
  obtain ⟨E,instG,instN,instC,⟨m⟩⟩ := hm ht hab hr hc hd hca hcb hcs d
  exact m.realize (Data.holo ht)

end Goldberg
