import Goldberg.Monodromy.OuterLiftCyclic
import Goldberg.Monodromy.OuterLift
import Goldberg.DerivativeBounds.ModeSumLift
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
namespace Goldberg.Outer
open Words Set UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
set_option maxHeartbeats 1000000

theorem chart_exists {g : SL(2,ℤ)} (hg : halfTrace g = 7) :
    ∃ C : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ C z) ∧
      (∀ z : ℂ, 0 < z.im → ‖Complex.exp (C z)‖ ∈ Ioo (innerRadius 7) 1) ∧
      ∀ x : ℍ, C (g • x : ℍ) = C x + period := by
  have hK : 1 < halfTrace g := by rw [hg]; norm_num
  have hc : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast lower_left_nonzero g hK
  have hd : (g 0 0 : ℝ)*g 1 1 - g 0 1*(g 1 0 : ℝ) = 1 := by
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  obtain ⟨p,q,ht,hpq,hp,hne⟩ := eigenvalues (T := (g 0 0 : ℝ) + g 1 1) hK
    (by unfold halfTrace tr; rw [Matrix.trace_fin_two, Int.cast_add]; ring)
  rw [hg] at hK hp
  let A := conjugacy (g 1 0) (g 1 1) p q
  have hA {z : ℂ} (hz : 0 < z.im) : 0 < (A z).im := conjugacy_pos hc _ hne hz
  refine ⟨channel 7 ∘ A,?_,fun _ hz => channel_norm hK (hA hz),?_⟩
  · intro z hz
    have hs := Complex.mem_slitPlane_iff.mpr (Or.inr (hA hz).ne')
    have ha : DifferentiableAt ℂ A z := conjugacy_holo hc _ _ _ hz
    exact ((Complex.differentiableAt_log hs).comp z ha).const_mul _
  · intro x
    have he : A (g • x : ℍ) = (↑(p^2) : ℂ) * A x := by
      apply conjugacy_action hc hd ht hpq x.im_pos (g • x : ℍ).im_pos
      rw [coe_specialLinearGroup_apply]
      simp
    rw [Function.comp_apply,he,hp,channel_shift hK (hA x.im_pos)]
    rfl

end Goldberg.Outer
