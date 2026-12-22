import Goldberg.DerivativeBounds.ModeSumEstimate
import Goldberg.DerivativeBounds.ModeSumInputs
import Goldberg.DerivativeBounds.CoreRealRows
import Goldberg.Definitions.BandConstants
import Goldberg.Minimization.Coalescence
import Goldberg.Definitions.Profile

/-! Combining the analytic and finite estimates at the ordinary real row.
No derivative estimate or numerical certificate is supplied by the caller. -/
noncomputable section
namespace Goldberg
open Annular Critical Set

namespace Annular.Presentation

variable {f g : ℂ → ℂ} {n : ℕ} {x : Fin n → ℂ} {J C a b c d : ℝ}

theorem log_bound (hp : Presentation f n J C a b c d) (hj : 0 < J)
    {t goal : ℝ} {N D : ℕ}
    (ht : t ∈ Ioo 0.0255 1) (hN : 2 ≤ N)
    (row : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ Real.log (0.0255 / J) →
      Cert.RowEstimate 0.0255 0.026 0.7 t C (n:ℝ) a b c d goal N D (Real.log (0.0255/J)) ξ)
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ ≤ 0.0255)
    (hg : AnalyticOnNhd ℂ g disk) : LogBound g goal := by
  obtain ⟨L,Φ,hL,hG,hΦ,he,henv⟩ := hp
  obtain ⟨hξ,hξ',_⟩ := circularLiftBoundaryBounds
    (show 0 < (0.0255:ℝ) by norm_num) (by norm_num) ht hj hL hG (Nat.succ_pos 0)
  exact apply_row hj hL hG hΦ he henv hN (row _ hξ hξ') hf hx hg

theorem bound_21 {x : Fin 2 → ℂ} (hp : Presentation f 2 (innerRadius 3) 59 15 19 15 19)
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ ≤ 0.0255)
    (hg : AnalyticOnNhd ℂ g disk) : LogBound g 34 := by
  refine hp.log_bound (Real.exp_pos _) (t := 0.17) (N := 5) (D := 6)
    (by norm_num [Ioo]) (by decide) ?_ hf hx hg
  intro ξ hξ hξ'
  simpa only [Nat.cast_ofNat] using
    Cert.certificate_21 Band.width_three.1 Band.width_three.2 hξ hξ'

theorem bound_31_zero {x : Fin 3 → ℂ}
    (hp : Presentation f 3 (innerRadius 5) 66 7 29 21 34)
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ ≤ 0.0255)
    (hg : AnalyticOnNhd ℂ g disk) : LogBound g 19 := by
  refine hp.log_bound (Real.exp_pos _) (t := 0.14) (N := 3) (D := 4)
    (by norm_num [Ioo]) (by decide) ?_ hf hx hg
  intro ξ hξ hξ'
  simpa only [Nat.cast_ofNat] using
    Cert.certificate_31_zero Band.width_five.1 Band.width_five.2 hξ hξ'

theorem bound_31_one {x : Fin 1 → ℂ}
    (hp : Presentation f 1 (innerRadius 5) 66 10 28 6 20)
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ ≤ 0.0255)
    (hg : AnalyticOnNhd ℂ g disk) : LogBound g 19 := by
  refine hp.log_bound (Real.exp_pos _) (t := 0.14) (N := 3) (D := 4)
    (by norm_num [Ioo]) (by decide) ?_ hf hx hg
  intro ξ hξ hξ'
  simpa only [Nat.cast_one] using
    Cert.certificate_31_one Band.width_five.1 Band.width_five.2 hξ hξ'

theorem bound_32_zero {x : Fin 3 → ℂ}
    (hp : Presentation f 3 (innerRadius 5) 66 21 34 7 29)
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ ≤ 0.0255)
    (hg : AnalyticOnNhd ℂ g disk) : LogBound g 33 := by
  refine hp.log_bound (Real.exp_pos _) (t := 0.14) (N := 3) (D := 4)
    (by norm_num [Ioo]) (by decide) ?_ hf hx hg
  intro ξ hξ hξ'
  simpa only [Nat.cast_ofNat] using
    Cert.certificate_32_zero Band.width_five.1 Band.width_five.2 hξ hξ'

theorem bound_32_one {x : Fin 2 → ℂ}
    (hp : Presentation f 2 (innerRadius 5) 66 26 26 4 13)
    (hf : Factored f g x) (hx : ∀ i, ‖x i‖ ≤ 0.0255)
    (hg : AnalyticOnNhd ℂ g disk) : LogBound g 36 := by
  refine hp.log_bound (Real.exp_pos _) (t := 0.14) (N := 3) (D := 4)
    (by norm_num [Ioo]) (by decide) ?_ hf hx hg
  intro ξ hξ hξ'
  simpa only [Nat.cast_ofNat] using
    Cert.certificate_32_one Band.width_five.1 Band.width_five.2 hξ hξ'

end Annular.Presentation

theorem mode_bounds_split (h : SplitPresentation) : BoundsSplit := by
  intro f a b s ht hab hr g hg hf
  let x : Fin 2 → ℂ := ![a,b]
  have hF : Factored f g x := by
    intro z hz
    simpa [x,Fin.prod_univ_two] using hf z hz
  refine (h ht hab hr).bound_21 hF ?_ hg
  intro i
  apply le_trans _ hr
  apply le_radius
  apply ht.marked.mpr
  fin_cases i <;> simp [x]

theorem mode_bounds_three (h : ThreePresentation) : BoundsThree := by
  intro f A B hd h3 hn hn' hr
  obtain ⟨h1,h2⟩ := h hd h3 hn hn' hr
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with e | e
  · rw [e]
    obtain ⟨hp,hq⟩ := h1 e
    intro x y g u hx hy hg hu hf hF
    exact ⟨hp.bound_31_zero hf (fun i ↦ (hx i).trans hr) hg,
      hq.bound_31_one hF (fun i ↦ (hy i).trans hr) hu⟩
  · rw [e]
    obtain ⟨hp,hq⟩ := h2 e
    intro x y g u hx hy hg hu hf hF
    exact ⟨hp.bound_32_zero hf (fun i ↦ (hx i).trans hr) hg,
      hq.bound_32_one hF (fun i ↦ (hy i).trans hr) hu⟩

end Goldberg
