import Goldberg.OuterLiftCyclic
import Goldberg.OuterLiftFloor

/-! Preserve the lane coordinate of the actual lift for analytic continuation
across arcs that avoid all marked radii. -/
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

structure Chart {f : ℂ → ℂ} (hf : Exterior f) (L C : ℂ → ℂ) (H : C(strip,ℍ)) : Prop where
  lift : TraceLift L
  map : lambdaPunctured ∘ H = hf.map
  holo : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ C z
  positive : ∀ z : ℂ, 0 < z.im → Real.log (innerRadius 7) < (C z).re
  agree : ∀ z : strip, height L (Complex.exp z) = (C (H z)).re - Real.log (innerRadius 7)

theorem Realizes.chart {f : ℂ → ℂ} {hf : Exterior f} {u : Runs} (hu : Realizes hf u)
    (ht : (runMatrix u).trace = -14) : ∃ L C H, Chart hf L C H := by
  have hg : halfTrace (wordSL u) = 7 := by
    unfold halfTrace tr
    rw [wordSL_trace,ht]
    norm_num
  obtain ⟨C,hC,hm,hs⟩ := chart_exists hg
  obtain ⟨H,hH,he⟩ := hu
  let D (z : ℂ) := C (complexLift H z) - z
  have hd (z : ℂ) (hz : z ∈ strip) : DifferentiableAt ℂ D z := by
    have hp : 0 < (complexLift H z).im := by
      rw [complexLift_apply H ⟨z,hz⟩]
      exact (H _).im_pos
    exact ((hC _ hp).comp z (hf.holomorphic hH z hz)).sub (differentiableAt_id (𝕜:=ℂ) (x:=z))
  have hp (z : ℂ) (hz : z ∈ strip) : D (z + period) = D z := by
    change C (complexLift H (shift ⟨z,hz⟩)) - _ = C (complexLift H (⟨z,hz⟩ : strip)) - _
    rw [complexLift_apply,he,hs,complexLift_apply,add_sub_add_right_eq_sub]
  let L := D ∘ Complex.log
  have ha (z : strip) : L (Complex.exp z) = C (H z) - z.val := by
    obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z))
    have hP : Function.Periodic (strip.indicator D) period := by
      intro w
      by_cases hw : w ∈ strip
      · rw [indicator_of_mem ((strip_add_iff w).2 hw),indicator_of_mem hw,hp w hw]
      rw [indicator_of_notMem (mt (strip_add_iff w).1 hw),indicator_of_notMem hw]
    have hh := hP.zsmul n z
    rw [zsmul_eq_mul,show z.val + n * period = Complex.log (Complex.exp z) from e.symm,
      indicator_of_mem (log_mem z.property),indicator_of_mem z.property] at hh
    change D (Complex.exp z).log = _
    rw [hh]
    unfold D
    rw [complexLift_apply]
  refine ⟨L,C,H,⟨periodic_quotient hd hp,?_⟩,hH,hC,?_,?_⟩
  · intro z hz
    let v : strip := ⟨Complex.log z,log_mem hz⟩
    have hw : z * Complex.exp (L z) = Complex.exp (C (H v)) := by
      have hv := ha v
      rw [show Complex.exp v = z from Complex.exp_log (ann_ne hz)] at hv
      rw [hv,Complex.exp_sub,show Complex.exp v = z from Complex.exp_log (ann_ne hz),
        mul_div_cancel₀ _ (ann_ne hz)]
    rw [hw]
    exact hm _ (H v).im_pos
  · intro z hz
    have h := Real.log_lt_log (show 0 < innerRadius 7 from Real.exp_pos _) (hm z hz).1
    rwa [Complex.norm_exp,Real.log_exp] at h
  · intro z
    rw [height,ha,Complex.norm_exp,Real.log_exp,Complex.sub_re]
    ring

end Goldberg.Outer
