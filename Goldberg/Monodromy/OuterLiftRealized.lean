import Goldberg.Monodromy.OuterLiftIndex
import Goldberg.Monodromy.OuterLiftEuclid

/-! A single modular lift supplies the trace bound and both divisor counts. -/
noncomputable section
namespace Goldberg.Outer
open Words Critical UpperHalfPlane Set Matrix.ProjectiveSpecialLinearGroup
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
set_option maxHeartbeats 700000

variable {f : ℂ → ℂ} {hf : Exterior f} {u : Runs}

def Realizes {f : ℂ → ℂ} (hf : Exterior f) (u : Runs) : Prop :=
  ∃ H : C(strip,ℍ), lambdaPunctured ∘ H = hf.map ∧ ∀ z, H (shift z) = wordSL u • H z

def anchor : strip :=
  ⟨Complex.log (↑(0.5 : ℝ)),log_mem (by
    change ‖(↑(0.5:ℝ) : ℂ)‖ ∈ Ioo 0.0255 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    constructor <;> norm_num)⟩

theorem Exterior.realizes (hf : Exterior f) : ∃ u, Realizes hf u := by
  obtain ⟨e,he⟩ := lambdaPunctured_quotientCovering.surjective (hf.map anchor)
  let b : lambdaPunctured ⁻¹' {hf.map anchor} := ⟨e,he⟩
  obtain ⟨H,_,hH,hs⟩ := hf.strip_lift anchor b
  obtain ⟨g,hg,eg⟩ := (TwoPoint.liftLabel b (TwoPoint.classOf (hf.loop anchor))).property
  obtain ⟨u,hu⟩ := gamma_two_words g hg
  refine ⟨u,H,hH,fun z => ?_⟩
  rw [hs,Subgroup.smul_def,← eg,UpperHalfPlane.sl2zToPSL2R_smul]
  rcases hu with hu|hu
  · rw [hu]
  · rw [hu,ModularGroup.SL_neg_smul]

theorem Realizes.annulus (hu : Realizes hf u) (hK : 1 < halfTrace (wordSL u)) :
    AnnulusLift (halfTrace (wordSL u)) := by
  obtain ⟨H,hH,he⟩ := hu
  have hm (z : ℂ) (hz : z ∈ strip) : 0 < (complexLift H z).im := by
    rw [complexLift_apply H ⟨z,hz⟩]
    exact (H _).im_pos
  apply annulus_of_matrix (hf.holomorphic hH) hm _ hK
  intro z hz
  have e0 : (⟨complexLift H z,hm z hz⟩ : ℍ) = H ⟨z,hz⟩ :=
    UpperHalfPlane.ext (complexLift_apply H ⟨z,hz⟩)
  rw [e0]
  change complexLift H (shift ⟨z,hz⟩) = _
  rw [complexLift_apply, he]

theorem Realizes.trace (hu : Realizes hf u) : (runMatrix u).trace.natAbs ≤ 14 := by
  have h := matrix_trace_bound hu.annulus
  unfold tr at h
  rw [wordSL_trace] at h
  rw [abs_le] at h
  omega

theorem Realizes.sums {A B : Multiset ℂ} (hu : Realizes hf u)
    (hd : Data f A B) (hr : radius f ≤ 0.0255) : runSums u = ((A.card:ℤ),(B.card:ℤ)) := by
  obtain ⟨a,b,g,v,ha,hb,hg,hv,hgf,hvb⟩ := Critical.factor_data hd
  have hw : ‖Complex.exp anchor‖ ∈ Ioo 0.0255 1 := anchor.property
  have hz := mark_index hgf hg (fun i => ((ha i).trans hr).trans_lt hw.1) hw.2
  have ho := mark_index hvb hv (fun i => ((hb i).trans hr).trans_lt hw.1) hw.2
  obtain ⟨H,hH,hs⟩ := hu
  have hp : period ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply Prod.ext
  · obtain ⟨L,hL⟩ := lambda_log_exists true
    have h := vertical_index hf anchor (b := true) (fun _ => rfl) hz hH hL
    rw [hs,hL.word] at h
    have p := mul_right_cancel₀ hp h
    simp only [ite_true] at p
    exact_mod_cast p
  · obtain ⟨L,hL⟩ := lambda_log_exists false
    have h := vertical_index hf anchor (b := false) (fun _ => rfl) ho hH hL
    rw [hs,hL.word] at h
    have p := mul_right_cancel₀ hp h
    simp only [Bool.false_eq_true,ite_false] at p
    exact_mod_cast p

end Goldberg.Outer
