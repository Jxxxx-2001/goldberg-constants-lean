import Goldberg.DerivativeBounds.ModeSumInputs

/-! Fixed modular functions and degree-one lifts. All Fourier bounds are properties
of just H₂ and H₃, independent of the competitor. -/
noncomputable section
namespace Goldberg.Annular
open Set

def HolAnn (J : ℝ) (H : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ∈ Ioo J 1 → DifferentiableAt ℂ H z

def ModelLog (H : ℂ → ℂ) (n : ℕ) (J : ℝ) (Y : ℂ → ℂ) : Prop :=
  HolAnn J Y ∧ ∀ w : ℂ, ‖w‖ ∈ Ioo J 1 → H w = w^n * Complex.exp (Y w)

def Through (f H : ℂ → ℂ) (J : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, HolAnn 0.0255 L ∧
    (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1) ∧
    (∀ z : ℂ, ‖z‖ ∈ Ioo 0.0255 1 → f z = H (z * Complex.exp (L z)))

def reverseCover (J : ℝ) (H : ℂ → ℂ) (w : ℂ) : ℂ := 1 / H ((J:ℂ)/w)

def SplitLifts (H₂ : ℂ → ℂ) : Prop :=
  ∀ {f : ℂ → ℂ} {a b s : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    Through f H₂ (innerRadius 3)

def ThreeLifts (H₃ : ℂ → ℂ) : Prop :=
  ∀ {f : ℂ → ℂ} {A B : Multiset ℂ}, Data f A B → A.card = 3 →
    0 < B.card → B.card < 3 → radius f ≤ 0.0255 →
      (B.card = 1 → Through f H₃ (innerRadius 5)) ∧
      (B.card = 2 → Through f (reverseCover (innerRadius 5) H₃) (innerRadius 5))

structure TwoModel (H₂ Y₂ : ℂ → ℂ) : Prop where
  logY : ModelLog H₂ 2 (innerRadius 3) Y₂
  envY : Envelope Y₂ (innerRadius 3) 0.7 59 15 19 15 19

structure ThreeModel (H₃ Y Z : ℂ → ℂ) : Prop where
  logY : ModelLog H₃ 3 (innerRadius 5) Y
  logZ : ModelLog (swap H₃) 1 (innerRadius 5) Z
  envY : Envelope Y (innerRadius 5) 0.7 66 7 29 21 34
  envZ : Envelope Z (innerRadius 5) 0.7 66 10 28 6 20
  envZY : Envelope (fun w => Z w - Y w) (innerRadius 5) 0.7 66 4 13 26 26

end Goldberg.Annular
