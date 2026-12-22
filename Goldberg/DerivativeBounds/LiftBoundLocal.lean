import Goldberg.Shared.ModularLambdaCovering
import Goldberg.Monodromy.TwoPointExtension
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A local Schwarz estimate for the modular covering, uniform in the sheet
chosen above the centre. No choice of a fundamental domain is needed. -/
noncomputable section
open Set Metric Filter UpperHalfPlane
open scoped Topology ComplexConjugate
open BelgianChocolate.ModularLambdaRatio

namespace Goldberg.LiftBound

theorem cayley_denom (u v : ℍ) : (u : ℂ) - conj (v : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.im (sub_eq_zero.mp h)
  rw [Complex.conj_im] at he
  change u.im = -v.im at he
  linarith [u.im_pos, v.im_pos]

theorem cayley_norm (u v : ℍ) :
    ‖((u:ℂ) - (v:ℂ)) / ((u:ℂ) - conj (v:ℂ))‖ = Real.tanh (dist u v / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, norm_div, dist_eq_norm, dist_eq_norm]

def jump : ℝ := 2 * Real.artanh (1/2)

/-- Schwarz for a ball in the source and the hyperbolic metric in the range. -/
theorem schwarz_half {c : ℂ} {R : ℝ} (hR : 0 < R) (g : ℂ → ℍ)
    (hg : DifferentiableOn ℂ (fun z => (g z : ℂ)) (ball c R))
    {w : ℂ} (hw : dist w c ≤ R/2) : dist (g w) (g c) ≤ jump := by
  let k : ℂ → ℂ := fun z => ((g z : ℂ) - (g c : ℂ)) / ((g z : ℂ) - conj (g c : ℂ))
  have hk : DifferentiableOn ℂ k (ball c R) :=
    (hg.sub (differentiableOn_const _)).div (hg.sub (differentiableOn_const _))
      (fun z _ => cayley_denom (g z) (g c))
  have hz : k c = 0 := by simp [k]
  have hm : MapsTo k (ball c R) (closedBall (k c) 1) := by
    rw [hz]
    intro z _
    rw [mem_closedBall_zero_iff]
    exact (cayley_norm (g z) (g c)).trans_le (Real.tanh_lt_one _).le
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hk hm
    (show w ∈ ball c R from mem_ball.mpr (by linarith))
  rw [hz, dist_zero_right] at he
  have ht : Real.tanh (dist (g w) (g c) / 2) ≤ 1/2 := by
    rw [← cayley_norm]
    refine he.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hR]
    linarith
  have h := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (by norm_num) ht
  rw [Real.artanh_tanh] at h
  unfold jump
  linarith

/-- A lift whose value at the centre is prescribed. -/
theorem lift_ball {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c R))
    (hm : MapsTo f (ball c R) ({0,1}ᶜ : Set ℂ))
    {v : ℍ} (hv : lambdaRatio v = f c) :
    ∃ g : ℂ → ℍ, g c = v ∧
      DifferentiableOn ℂ (fun z => (g z : ℂ)) (ball c R) ∧
      ∀ z ∈ ball c R, lambdaRatio (g z) = f z := by
  classical
  let _ : ContractibleSpace (ball c R) :=
    (convex_ball c R).contractibleSpace ⟨c,mem_ball_self hR⟩
  let _ : LocallyPathConnectedSpace (ball c R) := isOpen_ball.locallyPathConnectedSpace
  let F : C(ball c R, ↥({0,1}ᶜ : Set ℂ)) :=
    ⟨fun x => ⟨f x, hm x.property⟩, hf.continuousOn.mapsToRestrict hm⟩
  let c' : ball c R := ⟨c,mem_ball_self hR⟩
  obtain ⟨G,⟨h0,hG⟩,_⟩ := lambdaPunctured_isCoveringMap.existsUnique_continuousMap_lifts F c' v
    (Subtype.ext hv)
  let g : ℂ → ℍ := fun z => if hz : z ∈ ball c R then G ⟨z,hz⟩ else v
  have eg (z : ℂ) (hz : z ∈ ball c R) : g z = G ⟨z,hz⟩ := by simp only [g, hz, dite_true]
  have ge : ∀ z ∈ ball c R, lambdaRatio (g z) = f z := by
    intro z hz
    rw [eg z hz]
    exact congrArg Subtype.val (congrFun hG ⟨z,hz⟩)
  refine ⟨g, (eg c c'.property).trans h0, ?_, ge⟩
  have hg : ContinuousOn (fun z => (g z : ℂ)) (ball c R) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (UpperHalfPlane.continuous_coe.comp G.continuous).congr fun z =>
      congrArg UpperHalfPlane.coe (eg z z.property).symm
  have hLam : DifferentiableOn ℂ (lambdaRatio ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  apply TwoPoint.differentiableOn_continuous_lift (h := lambdaRatio ∘ ofComplex)
    isOpen_ball hg hf
  · intro z _
    exact hLam.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (g z).im_pos)
  · exact fun z _ => lambdaRatio_deriv_ne_zero (g z)
  · intro z hz
    simpa only [Function.comp_apply, ofComplex_apply] using ge z hz

end Goldberg.LiftBound
