import Goldberg.Monodromy.OuterLiftStrip
import Goldberg.Monodromy.OuterLiftBound

/-! The trace inequality for the actual projected circle on any sheet. -/
noncomputable section
namespace Goldberg.Outer
open Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
open TwoPoint

variable {f : ℂ → ℂ}

theorem Exterior.annulus_of_loop (hf : Exterior f) (w : strip)
    (e : lambdaPunctured ⁻¹' {hf.map w}) (g : SL(2,ℤ))
    (heq : sl2zToPSL2R g = (liftLabel e (classOf (hf.loop w))).val)
    (hK : 1 < halfTrace g) : AnnulusLift (halfTrace g) := by
  obtain ⟨H,_,hH,he⟩ := hf.strip_lift w e
  have hm (z : ℂ) (hz : z ∈ strip) : 0 < (complexLift H z).im := by
    rw [complexLift_apply H ⟨z,hz⟩]
    exact (H _).im_pos
  apply annulus_of_matrix (hf.holomorphic hH) hm _ hK
  intro z hz
  have e0 : (⟨complexLift H z,hm z hz⟩ : ℍ) = H ⟨z,hz⟩ :=
    UpperHalfPlane.ext (complexLift_apply H ⟨z,hz⟩)
  rw [e0]
  change complexLift H (shift ⟨z,hz⟩) = _
  rw [complexLift_apply, he, Subgroup.smul_def,← heq, UpperHalfPlane.sl2zToPSL2R_smul]

theorem Exterior.smallTrace (hf : Exterior f) (w : strip) :
    SmallTrace (classOf (hf.loop w)) := by
  intro e g heq
  exact matrix_trace_bound (hf.annulus_of_loop w e g heq)

end Goldberg.Outer
