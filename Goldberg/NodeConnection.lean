import Goldberg.NodeModels
import Goldberg.NodeAverages

/-! Both logarithmic derivative bounds for arbitrary admissible maps,
from the single logarithmic derivative identity for lambda. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular Set Outer UpperHalfPlane
open scoped Real ComplexConjugate

local notation "J₂" => innerRadius 3
local notation "J₃" => innerRadius 5
local notation "σ₂" => Real.sqrt J₂
local notation "σ₃" => Real.sqrt J₃

variable {D E : ℂ → ℂ} {L M : C(ℍ,ℂ)}

theorem two_bound (ht : LambdaTheta) (hl : LambdaLog true L) : BoundsSplit := by
  have hp : 1 < (2:ℕ) := by decide
  have hy := (model_Y hp hl).1
  have h : Signal 2 true (shifted 2 (Y 2 L)) := by simpa using y_signal ht hp hl
  have hi := ((h.control hp).inner (Or.inl rfl) (shifted_hol hy 2)).trans inner_two
  have hs := h.symm hp
  have hr := h.turn
  have hv := h.central
  simp only [midRadius,K₂] at hy hi hs hr hv
  intro f a b s hf ha hb
  exact bounds_split hl (envelope_two hy hs hr hi hv) hf ha hb

theorem control_means (h : Controlled 3 D) (hd : HolAnn J₃ D)
    (hs : symmAt D (midRadius 3)) : Means D := by
  have hd' : HolAnn (innerRadius (K 3)) D := by rwa [K₃]
  refine ⟨by simpa only [midRadius,K₃] using hs,?_,h.outer hd'⟩
  simpa only [K₃] using (h.inner (Or.inr rfl) hd').trans inner_three

theorem combined {Y Z : ℂ → ℂ} (hy : HolAnn J₃ Y) (hz : HolAnn J₃ Z)
    (h : Signal 3 true (shifted 3 Y))
    (g : Signal 3 false (shifted (-2) (fun t => Z t - Y t))) :
    Means (shifted 1 Z) := by
  have hp : 1 < (3:ℕ) := by decide
  refine control_means ?_ (shifted_hol hz 1) ?_
  · intro x hx
    have hw : ‖exp x‖ ∈ Ioo J₃ 1 := by
      rw [← K₃]
      exact hx
    rw [shift_add hy hz hw]
    exact control_add hp h g x hx
  · intro z hz'
    have hw (w : ℂ) (hw : ‖w‖ = 1) : ‖(midRadius 3:ℂ)*w‖ ∈ Ioo J₃ 1 := by
      simpa only [midRadius,K₃] using central_mem hw
    rw [shift_add hy hz (hw _ (by rwa [norm_conj])),shift_add hy hz (hw _ hz'),
      h.symm hp _ hz',g.symm hp _ hz',map_add]

theorem three_bound (ht : LambdaTheta) (hl : LambdaLog true L) (hm : LambdaLog false M) :
    BoundsThree := by
  have hp : 1 < (3:ℕ) := by decide
  have hy := (model_Y hp hl).1
  have hz := (model_Z hp hm).1
  rw [K₃] at hy hz
  have hh : HolAnn J₃ (fun w => Z 3 M w - Y 3 L w) :=
    fun w hw => (hz _ hw).sub (hy _ hw)
  have h : Signal 3 true (shifted 3 (Y 3 L)) := by simpa using y_signal ht hp hl
  have g := zy_signal ht hl hm
  obtain ⟨ha,hb,hc⟩ := from_signals hy hz h g
    (control_means (h.control hp) (shifted_hol hy _) (h.symm hp))
    (combined hy hz h g) (control_means (g.control hp) (shifted_hol hh _) (g.symm hp))
  intro f A B hf h1 h2 h3 hr
  exact bounds_three hl hm ha hb hc hf h1 h2 h3 hr

theorem bounds (ht : LambdaTheta) : BoundsSplit ∧ BoundsThree := by
  obtain ⟨L,hl⟩ := lambda_log_exists true
  obtain ⟨M,hm⟩ := lambda_log_exists false
  exact ⟨two_bound ht hl,three_bound ht hl hm⟩

end Goldberg.Node
#print axioms Goldberg.Node.bounds
