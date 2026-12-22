import Goldberg.DerivativeBounds.ModeSumData
import Goldberg.Definitions.Basic

/-! Modular estimates used in the annular bounds. -/
namespace Goldberg
open Annular

def SplitPresentation : Prop :=
  ∀ {f : ℂ → ℂ} {a b s : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    Presentation f 2 (innerRadius 3) 59 15 19 15 19

def ThreePresentation : Prop :=
  ∀ {f : ℂ → ℂ} {A B : Multiset ℂ}, Data f A B → A.card = 3 →
    0 < B.card → B.card < 3 → radius f ≤ 0.0255 →
      (B.card = 1 → Presentation f 3 (innerRadius 5) 66 7 29 21 34 ∧
        Presentation (swap f) 1 (innerRadius 5) 66 10 28 6 20) ∧
      (B.card = 2 → Presentation f 3 (innerRadius 5) 66 21 34 7 29 ∧
        Presentation (swap f) 2 (innerRadius 5) 66 26 26 4 13)

end Goldberg
