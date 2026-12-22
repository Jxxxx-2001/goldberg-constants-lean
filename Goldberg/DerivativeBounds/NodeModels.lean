import Goldberg.DerivativeBounds.NodeFlip
import Goldberg.DerivativeBounds.ModeSumTheta
import Goldberg.DerivativeBounds.ModeSumFinish

/-! Assembly of the three evaluations and four rows of logarithmic bounds. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular Set Outer UpperHalfPlane
open scoped Real

local notation "J₂" => innerRadius 3
local notation "J₃" => innerRadius 5
local notation "σ₂" => Real.sqrt J₂
local notation "σ₃" => Real.sqrt J₃

variable {D E : ℂ → ℂ} {L M : C(ℍ,ℂ)}

theorem add_samples {a b u v : ℂ} (ha : ‖a-u‖ ≤ 0.000005) (hb : ‖b-v‖ ≤ 0.000005) :
    Close a u ∧ Close (a+b) (u+v) ∧ Close b v := by
  unfold Close
  rw [add_sub_add_comm]
  exact ⟨by linarith,by linarith [norm_add_le (a-u) (b-v)],by linarith⟩

theorem fifth_a (h : Signal 3 true D) (g : Signal 3 false E) :
    Close (D (σ₃*ζ₅)) D₁a ∧ Close (D (σ₃*ζ₅) + E (σ₃*ζ₅)) (D₁a+D₃a) ∧
    Close (E (σ₃*ζ₅)) D₃a := by
  have ha := h.fifth 1
  have hb := g.fifth 1
  rw [pow_one] at ha hb
  rw [ha,hb]
  exact add_samples eval_a.1 eval_a.2

theorem fifth_b (h : Signal 3 true D) (g : Signal 3 false E) :
    Close (D (σ₃*ζ₅^2)) D₁b ∧ Close (D (σ₃*ζ₅^2) + E (σ₃*ζ₅^2)) (D₁b+D₃b) ∧
    Close (E (σ₃*ζ₅^2)) D₃b := by
  rw [h.fifth,g.fifth]
  exact add_samples eval_b.1 eval_b.2

theorem shift_add {Y Z : ℂ → ℂ} (hy : HolAnn J₃ Y) (hz : HolAnn J₃ Z)
    {w : ℂ} (hw : ‖w‖ ∈ Ioo J₃ 1) :
    shifted 1 Z w = shifted 3 Y w + shifted (-2) (fun t => Z t - Y t) w := by
  have he := ((hz _ hw).hasDerivAt.sub (hy _ hw).hasDerivAt).deriv
  change deriv (fun t => Z t - Y t) w = _ at he
  unfold shifted euler
  rw [he]
  push_cast
  ring

theorem central_mem {z : ℂ} (hz : ‖z‖ = 1) : ‖(σ₃:ℂ)*z‖ ∈ Ioo J₃ 1 := by
  rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [midRadius,K₃] using rad_mem (by decide : 1 < (3:ℕ))

theorem from_signals {Y Z : ℂ → ℂ}
    (hy : HolAnn J₃ Y) (hz : HolAnn J₃ Z)
    (h : Signal 3 true (shifted 3 Y))
    (g : Signal 3 false (shifted (-2) (fun t => Z t - Y t)))
    (m₁ : Means (shifted 3 Y)) (m₂ : Means (shifted 1 Z))
    (m₃ : Means (shifted (-2) (fun t => Z t - Y t))) :
    Envelope Y J₃ 0.7 66 7 29 21 34 ∧ Envelope Z J₃ 0.7 66 10 28 6 20 ∧
    Envelope (fun t => Z t - Y t) J₃ 0.7 66 4 13 26 26 := by
  obtain ⟨ha,hc,he⟩ := fifth_a h g
  obtain ⟨hb,hd,hf⟩ := fifth_b h g
  rw [← shift_add hy hz (central_mem ζ₅_norm)] at hc
  rw [← shift_add hy hz (central_mem (show ‖ζ₅^2‖ = 1 by rw [norm_pow,ζ₅_norm,one_pow]))] at hd
  exact ⟨envelope_three hy m₁ table1 ha hb,envelope_three hz m₂ table2 hc hd,
    envelope_three (fun w hw => (hz w hw).sub (hy w hw)) m₃ table3 he hf⟩

theorem y_signal {p : ℕ} (ht : LambdaTheta) (hp : 1 < p) (hl : LambdaLog true L) :
    Signal p true (shifted p (Y p L)) := fun _ hx => ht.shifted_Y hp hl hx

theorem zy_signal (ht : LambdaTheta) (hl : LambdaLog true L) (hm : LambdaLog false M) :
    Signal 3 false (shifted (-2) (fun w => Z 3 M w - Y 3 L w)) := by
  intro x hx
  norm_num [ProductAt] at *
  convert ht.shifted_ZY (by decide : 1 < (3:ℕ)) hl hm hx using 1 <;> norm_num

end Goldberg.Node
