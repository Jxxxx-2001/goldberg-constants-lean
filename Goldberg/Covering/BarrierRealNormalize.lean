import Goldberg.Covering.BarrierRealInverse
import Goldberg.Covering.BarrierRealDisk
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic

/-! A Riemann chart fixing an axial interior point and an axial boundary
direction commutes with reflection. Uniqueness up to rotation suffices. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Metric TauCeti
open scoped ComplexConjugate

private def mirror (z : ℂ) := -conj z

@[simp] private theorem mirror_invol (z : ℂ) : mirror (mirror z) = z := by simp [mirror]

private theorem mirror_bij {U : Set ℂ} (h : MapsTo mirror U U) : BijOn mirror U U := by
  refine ⟨h,fun x _ y _ he => ?_,fun x hx => ⟨mirror x,h hx,mirror_invol x⟩⟩
  simpa only [mirror_invol] using congrArg mirror he

private theorem rotation_bij {v : ℂ} (hv : ‖v‖ = 1) {U : Set ℂ}
    (hn : ∀ z w : ℂ, ‖z‖ = ‖w‖ → z ∈ U → w ∈ U) :
    BijOn (fun z => v*z) U U := by
  have h : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  refine ⟨fun z hz => hn z _ (by rw [norm_mul,hv,one_mul]) hz,
    fun _ _ _ _ he => mul_left_cancel₀ h he,?_⟩
  intro z hz
  exact ⟨z/v,hn z _ (by rw [norm_div,hv,div_one]) hz,mul_div_cancel₀ z h⟩

private theorem symmetric_of_mark {U : Set ℂ} {e p : ℂ} {f : ℂ → ℂ}
    (hJ : IsJordanDomain U) (hU : MapsTo mirror U U) (hp : p ∈ U) (hp' : mirror p = p)
    (he : e ∈ frontier U) (he' : mirror e = e) (hc : ContinuousOn f (closure U))
    (hd : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1)) (hz : f p = 0) (hi : f e = I) :
    ∀ z ∈ closure U, f (mirror z) = mirror (f z) := by
  let g := mirror ∘ f ∘ mirror
  have hmc : Continuous mirror := by unfold mirror; fun_prop
  have hgc : ContinuousOn g (closure U) :=
    hmc.comp_continuousOn (hc.comp hmc.continuousOn (hU.closure hmc))
  have hm : MapsTo mirror (ball (0:ℂ) 1) (ball 0 1) := by
    intro z hz; simpa [mirror,mem_ball] using hz
  have hgb : BijOn g U (ball 0 1) := (mirror_bij hm).comp (hb.comp (mirror_bij hU))
  have hgd : DifferentiableOn ℂ g U := by
    have hneg : MapsTo (fun z => -z) (conj '' U) U := by
      rintro _ ⟨z,hz,rfl⟩; exact hU hz
    have hd' := (hd.comp (differentiableOn_id.neg) hneg)
    have hd'' := (differentiableOn_conj_conj hd').neg
    apply hd''.mono
    intro z hz
    exact ⟨conj z,⟨z,hz,rfl⟩,conj_conj z⟩
  have hgz : g p = 0 := by simp [g,hp',hz,show mirror 0 = 0 by simp [mirror]]
  obtain ⟨u,hu⟩ := exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    hJ.isOpen hd hgd hb.injOn hgb.injOn hb.image_eq hgb.image_eq hp hz hgz
  have huk := hu.of_subset_closure hgc (continuousOn_const.mul hc) subset_closure (Subset.refl _)
  have hui := huk (frontier_subset_closure he)
  change mirror (f (mirror e)) = u.val * f e at hui
  rw [he',hi,show mirror I = I by simp [mirror]] at hui
  have hu1 : u.val = 1 := mul_right_cancel₀ I_ne_zero (hui.symm.trans (one_mul I).symm)
  intro z hzc
  have hs := huk hzc
  change mirror (f (mirror z)) = u.val * f z at hs
  rw [hu1,one_mul] at hs
  simpa only [mirror_invol] using congrArg mirror hs

theorem exists_symmetric_chart {U : Set ℂ} {e p : ℂ} (hJ : IsJordanDomain U)
    (hU : MapsTo (fun z : ℂ => -conj z) U U) (hp : p ∈ U) (hp' : -conj p = p)
    (he : e ∈ frontier U) (he' : -conj e = e) : ∃ f, SymmetricChart U e f := by
  obtain ⟨f,hc,hd,hb,hk,hf,hz⟩ := inverse_chart hJ hp
  have hn : ‖f e‖ = 1 := by simpa [mem_sphere] using hf.mapsTo he
  let v := I / f e
  have hv : ‖v‖ = 1 := by simp [v,hn]
  have hi : v * f e = I :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hcont : ContinuousOn (fun z => v*f z) (closure U) := continuousOn_const.mul hc
  have hholo : DifferentiableOn ℂ (fun z => v*f z) U := hd.const_mul v
  have hball : BijOn (fun z => v*f z) U (ball 0 1) :=
    (rotation_bij (U := ball 0 1) hv (by intro x y he; simp [mem_ball,he])).comp hb
  refine ⟨_,hcont,hholo,hball,?_,?_,hi,?_⟩
  · exact (rotation_bij (U := closedBall 0 1) hv
      (by intro x y he; simp [mem_closedBall,he])).comp hk
  · exact (rotation_bij (U := sphere 0 1) hv
      (by intro x y he; simp [he])).comp hf
  exact symmetric_of_mark hJ hU hp hp' he he' hcont hholo hball (by simp [hz]) hi

private theorem mirror_mid : -conj (point 0 (1/2)) = point 0 (1/2) := by
  apply Complex.ext <;> simp

theorem exists_lens_chart : ∃ f, SymmetricChart lens 0 f :=
  exists_symmetric_chart lens_jordan lens_symmetry lens_mid mirror_mid lens_zero_frontier
    (by simp)

theorem exists_upperDisk_chart : ∃ g, SymmetricChart upperDisk I g :=
  exists_symmetric_chart upperDisk_jordan upperDisk_symmetry upperDisk_mid mirror_mid
    upperDisk_I_frontier (by simp)

end Goldberg.Barrier
