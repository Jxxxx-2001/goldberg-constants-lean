import Goldberg.Variation.SurgeryReadout
import Goldberg.Variation.SurgerySubstitution

/-! A space of traces is specified independently of the perturbation
and the initial function. Only ordinary scalar substitution on the
overlap is required. Its normalization uses the original derivative. -/
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Goldberg.Surgery

def overlap (c : ℂ) (ρ r : ℝ) := collar c ρ ∩ ball c r

structure TraceSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (ρ r : ℝ) where
  e : ℂ → E →L[ℝ] ℂ
  sep : ∀ u v, (∀ w ∈ overlap c ρ r, e w u = e w v) → u = v
  z : E
  coord : ∀ w ∈ overlap c ρ r, e w z = w
  B : ℂ → E
  field : ∀ β w, w ∈ overlap c ρ r → e w (B β) = fieldB β w
  I : E →L[ℝ] E
  O : E →L[ℝ] E
  jump : I - O = .id ℝ E
  inside : ℂ → E →L[ℝ] ℂ
  outside : ℂ → E →L[ℝ] ℂ
  readI : ∀ w ∈ overlap c ρ r, ∀ v, e w (I v) = inside w v
  readO : ∀ w ∈ overlap c ρ r, ∀ v, e w (O v) = outside w v
  bound : ∀ w ∈ ball c r, ∀ v : E, ‖inside w v‖ ≤ 2 * ‖v‖
  holo : ∀ v : E, DifferentiableOn ℂ (fun w => inside w v) (ball c r)
  coeff : ℕ → E →L[ℝ] ℂ
  summable : ∀ v, Summable (fun n => ‖coeff n v‖)
  coeff_le : ∀ v, (∑' n, ‖coeff n v‖) ≤ ‖v‖
  series : ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ → ∀ v,
    outside w v = outerSeries c ρ (fun n => coeff n v) w
  pole : ∀ A : ℂ, ∃ u : E, (∀ w ∈ overlap c ρ r, e w u = A / (w-c)) ∧
    (fun n => coeff n u) = poleMode A ρ

namespace TraceSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℂ} {ρ r R : ℝ} {f g : ℂ → ℂ} {F G : E → E}
variable (T : TraceSpace E c ρ r)

def eval (f : ℂ → ℂ) (w : ℂ) : E →L[ℝ] ℂ := deriv f w • T.e w

theorem eval_apply (f : ℂ → ℂ) (w : ℂ) (v : E) : T.eval f w v = deriv f w * T.e w v := rfl

def Substitution (f g : ℂ → ℂ) (G : E → E) : Prop :=
  ∀ᶠ u in 𝓝 T.z, ∀ w ∈ overlap c ρ r, T.eval f w (G u) = g (T.e w u)

def Substitutions (f : ℂ → ℂ) : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g disk →
    ∃ G : E → E, AnalyticAt ℝ G T.z ∧ T.Substitution f g G

theorem deriv_id (hf : DifferentiableOn ℂ f disk)
    (hd : ∀ w ∈ overlap c ρ r, deriv f w ≠ 0)
    (hF : AnalyticAt ℝ F T.z) (hs : T.Substitution f f F) :
    HasFDerivAt F (.id ℝ E) T.z := by
  refine substitution_derivative (S := overlap c ρ r) (eval := T.eval f)
    (fun w hw => hf.differentiableAt (disk_open.mem_nhds hw.1.1))
    hF.differentiableAt T.coord (fun w _ => T.eval_apply f w) hs ?_
  intro u v he
  apply T.sep
  intro w hw
  exact mul_left_cancel₀ (hd w hw) (he w hw)

theorem one_mode (hc : deriv f c = 0) (hp : 0 < ρ)
    (hd : ∀ w ∈ overlap c ρ r, deriv f w ≠ 0)
    (A : ℂ) (hs : T.Substitution f (forcing f c A) G) :
    (fun n => T.coeff n (G T.z)) = poleMode A ρ := by
  obtain ⟨u,hu,he⟩ := T.pole A
  have h : G T.z = u := by
    apply T.sep
    intro w hw
    have hn : w ≠ c := fun e => hw.1.2 (e.symm ▸ mem_closedBall_self hp.le)
    have hval := Filter.Eventually.self_of_nhds hs w hw
    rw [T.eval_apply,T.coord w hw] at hval
    rw [hu w hw,← forcing_normalized hc hn (hd w hw) A,← hval,mul_div_cancel_left₀ _ (hd w hw)]
  rwa [h]

end TraceSpace

theorem overlap_deriv {c : ℂ} {ρ r R : ℝ} {f : ℂ → ℂ}
    (hp : 0 < ρ) (hr : r < R)
    (hd : ∀ w ∈ closedBall c R, w ≠ c → deriv f w ≠ 0) :
    ∀ w ∈ overlap c ρ r, deriv f w ≠ 0 :=
  fun _ hw => hd _ (closedBall_subset_closedBall hr.le (ball_subset_closedBall hw.2))
    (fun e => hw.1.2 (e.symm ▸ mem_closedBall_self hp.le))

end Goldberg.Surgery
