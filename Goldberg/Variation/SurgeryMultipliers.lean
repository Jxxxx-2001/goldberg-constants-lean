import Goldberg.Variation.SurgeryComposition

/-! A fixed multiplier for each trace suffices. Finite pole factors
then act by finite compositions of a single continuous linear map. -/
noncomputable section
open Metric Set
namespace Goldberg.Surgery.TraceSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℂ} {ρ r : ℝ}
variable (T : TraceSpace E c ρ r)

def Multipliers : Prop :=
  ∀ u : E, ∃ D : E →L[ℝ] E, ∀ v w, w ∈ overlap c ρ r →
    T.e w (D v) = T.e w u * T.e w v

theorem pole_multiplier (hm : T.Multipliers) (n : ℕ) :
    ∃ D : E →L[ℝ] E, ∀ v w, w ∈ overlap c ρ r →
      T.e w (D v) = (1 / (w-c))^n * T.e w v := by
  obtain ⟨u,hu,_⟩ := T.pole 1
  obtain ⟨A,hA⟩ := hm u
  induction n with
  | zero =>
    refine ⟨.id ℝ E,fun v w hw => ?_⟩
    simp
  | succ n ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D.comp A,fun v w hw => ?_⟩
    rw [ContinuousLinearMap.comp_apply,hD _ w hw,hA _ w hw,hu w hw,pow_succ,mul_assoc]

end Goldberg.Surgery.TraceSpace
