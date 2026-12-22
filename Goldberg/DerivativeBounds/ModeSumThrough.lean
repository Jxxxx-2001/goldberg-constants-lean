import Goldberg.DerivativeBounds.ModeSumLog
import Goldberg.Monodromy.OuterLiftRealized

/-! Realized standard words give actual annular presentations with the
cover used in the modular coefficient estimates. -/
noncomputable section
namespace Goldberg.Annular
open Outer Words UpperHalfPlane Set
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
variable {p : ℕ} {f : ℂ → ℂ} {hf : Exterior f}

theorem channel_inv (hp : 1 < p) {z : ℂ} (hz : 0 < z.im) :
    u p (channel (K p) z) = z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ha := Complex.ofReal_ne_zero.mpr (Real.arcosh_pos (K_gt hp)).ne'
  rw [u,channel,← mul_assoc,← mul_assoc]
  have e : -((Real.arcosh (K p)/Real.pi:ℝ):ℂ) * Complex.I *
      ((Real.pi/Real.arcosh (K p):ℝ):ℂ) * Complex.I = 1 := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [e,one_mul,Complex.exp_log hn]

def toBand (p : ℕ) (z : ℂ) := channel (K p) (uncayley p z)

theorem toBand_mem (hp : 1 < p) {z : ℂ} (hz : 0 < z.im) :
    toBand p z ∈ band (innerRadius (K p)) :=
  channel_norm (K_gt hp) (uncayley_im hp hz)

theorem toBand_holo (hp : 1 < p) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (toBand p) z := by
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inr (uncayley_im hp hz).ne')
  exact (((Complex.differentiableAt_log hs).comp z (uncayley_holo p hz)).const_mul _)

theorem toBand_shift (hp : 1 < p) (w : ℍ) :
    toBand p ((standardSL p • w:ℍ):ℂ) = toBand p w + period := by
  rw [toBand,toBand,uncayley_action hp,channel_shift (K_gt hp) (uncayley_im hp w.im_pos)]

theorem cover_band (hp : 1 < p) (w : ℍ) :
    cover p (Complex.exp (toBand p w)) = lambdaRatio w := by
  rw [cover_eval hp (toBand_mem hp w.im_pos),τ,toBand,channel_inv hp
    (uncayley_im hp w.im_pos),cayley_uncayley hp w.im_pos,ofComplex_apply]

theorem through_of_strip {H : ℂ → ℂ} {J : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ strip, DifferentiableAt ℂ F z)
    (hm : ∀ z ∈ strip, ‖Complex.exp (F z)‖ ∈ Ioo J 1)
    (hp : ∀ z ∈ strip, F (z + period) = F z + period)
    (he : ∀ z ∈ strip, f (Complex.exp z) = H (Complex.exp (F z))) :
    Through f H J := by
  let D (z : ℂ) := F z - z
  have hD (z : ℂ) (hz : z ∈ strip) : DifferentiableAt ℂ D z :=
    (hF z hz).sub (differentiableAt_id (𝕜 := ℂ) (x := z))
  have h (z : ℂ) (hz : z ∈ strip) : D (z+period) = D z := by
    simp only [D,hp z hz,add_sub_add_right_eq_sub]
  have hv (z : ℂ) (hz : z ∈ ann) : z * Complex.exp (D (Complex.log z)) =
      Complex.exp (F (Complex.log z)) := by
    unfold D
    rw [Complex.exp_sub,Complex.exp_log (ann_ne hz),mul_div_cancel₀ _ (ann_ne hz)]
  refine ⟨fun z => D (Complex.log z),periodic_quotient hD h,?_,?_⟩
  · intro z hz
    rw [hv z hz]
    exact hm _ (log_mem hz)
  · intro z hz
    rw [hv z hz,← he _ (log_mem hz),Complex.exp_log (ann_ne hz)]

theorem through_standard (hp : 1 < p) (hs : Realizes hf (standardRuns p)) :
    Through f (cover p) (innerRadius (K p)) := by
  obtain ⟨G,hG,he⟩ := hs
  have hm (z : ℂ) (hz : z ∈ strip) : 0 < (complexLift G z).im := by
    rw [complexLift_apply G ⟨z,hz⟩]
    exact (G _).im_pos
  apply through_of_strip (F := fun z => toBand p (complexLift G z))
  · exact fun z hz => (toBand_holo hp (hm z hz)).comp z (hf.holomorphic hG z hz)
  · exact fun z hz => toBand_mem hp (hm z hz)
  · intro z hz
    change toBand p (complexLift G (shift ⟨z,hz⟩)) = _
    rw [complexLift_apply,he,complexLift_apply G ⟨z,hz⟩]
    exact toBand_shift hp _
  · intro z hz
    rw [complexLift_apply G ⟨z,hz⟩,cover_band hp]
    exact congrArg Subtype.val (congrFun hG ⟨z,hz⟩).symm

end Goldberg.Annular
