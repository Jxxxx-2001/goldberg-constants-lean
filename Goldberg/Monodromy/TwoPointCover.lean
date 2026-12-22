import Goldberg.Monodromy.TwoPoint
import Goldberg.Monodromy.TwoPointExtension
import Goldberg.Monodromy.TwoPointRegularity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

open Complex Set Metric Function

noncomputable section
namespace Goldberg.TwoPoint

abbrev disk : Set ℂ := ball 0 1
abbrev markedDisk (a s : ℂ) : Set ℂ := disk \ {a,s}
abbrev targetPlane : Set ℂ := ({0,1} : Set ℂ)ᶜ

/-- Removing even a countable set from the disk leaves a path-connected set. -/
theorem disk_sdiff_isPathConnected {S : Set ℂ} (hS : S.Countable) :
    IsPathConnected (disk \ S) := by
  let e : ℂ ≃ₜ disk := Homeomorph.unitBall
  let F : ℂ → ℂ := fun z => (e z : ℂ)
  have hinj : Injective F := Subtype.val_injective.comp e.injective
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hconn := (hS.preimage hinj).isPathConnected_compl_of_one_lt_rank hdim
  have hF : Continuous F := continuous_subtype_val.comp e.continuous
  have him : F '' (F ⁻¹' S)ᶜ = disk \ S := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(e w).property, hw⟩
    · intro hz
      obtain ⟨w,hw⟩ := e.surjective ⟨z,hz.1⟩
      have heq : F w = z := congrArg Subtype.val hw
      exact ⟨w, show F w ∉ S from heq.symm ▸ hz.2, heq⟩
  rw [← him]
  exact hconn.image hF

/-- The continuous map obtained by restricting the source and target. -/
def restricted {U V : Set ℂ} (f : ℂ → ℂ) (hc : ContinuousOn f U) (hm : MapsTo f U V) :
    C(U,V) := ⟨fun x => ⟨f x, hm x.property⟩, hc.mapsToRestrict hm⟩

/-- The pointed fundamental-group inclusion at a suitable sheet. -/
def pointedRangeInclusion {U V Y : Set ℂ} (F : C(U,Y)) (p : C(V,Y)) : Prop :=
  ∃ (a₀ : U) (e₀ : V) (he : p e₀ = F a₀),
    (FundamentalGroup.map F a₀).range ≤ (FundamentalGroup.mapOfEq p he).range

/-- Turn a covering-space lift into a complex-valued function on the original domain. -/
theorem continuous_lift_of_range {U V Y : Set ℂ} {h f : ℂ → ℂ}
    (hU : IsOpen U) (hpath : IsPathConnected U)
    (hf : ContinuousOn f U) (hmf : MapsTo f U Y)
    (hh : ContinuousOn h V) (hmh : MapsTo h V Y)
    (hcov : IsCoveringMap (restricted h hh hmh))
    (hrange : pointedRangeInclusion (restricted f hf hmf) (restricted h hh hmh)) :
    ∃ g : ℂ → ℂ, ContinuousOn g U ∧ MapsTo g U V ∧ EqOn (h ∘ g) f U := by
  classical
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hpath
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨a₀,e₀,he,hr⟩ := hrange
  obtain ⟨G,⟨_,hcomp⟩,_⟩ := hcov.existsUnique_continuousMap_lifts_of_range_le he hr
  let g : ℂ → ℂ := fun z => if hz : z ∈ U then (G ⟨z,hz⟩ : ℂ) else 0
  have hg (z : U) : g z = (G z : ℂ) := by simp [g,z.property]
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp G.continuous).congr (fun z => (hg z).symm)
  · intro z hz
    rw [show g z = (G ⟨z,hz⟩ : ℂ) from hg ⟨z,hz⟩]
    exact (G ⟨z,hz⟩).property
  · intro z hz
    change h (g z) = f z
    rw [show g z = (G ⟨z,hz⟩ : ℂ) from hg ⟨z,hz⟩]
    exact congrArg Subtype.val (congrFun hcomp ⟨z,hz⟩)

/-- Full two-position analytic step from the pointed monodromy inclusion. -/
theorem radius_rigidity_of_range {f h : ℂ → ℂ} {a s : ℂ} {μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ disk) (hs : s ∈ disk)
    (hf : DifferentiableOn ℂ f disk) (hh : DifferentiableOn ℂ h disk)
    (ha₀ : f a = 0) (hs₁ : f s = 1)
    (hh₀ : ∀ z ∈ disk, h z = 0 → z = -(μ:ℂ))
    (hh₁ : ∀ z ∈ disk, h z = 1 → z = (μ:ℂ))
    (hval₀ : h (-(μ:ℂ)) = 0) (hval₁ : h (μ:ℂ) = 1)
    (hmf : MapsTo f (markedDisk a s) targetPlane)
    (hmh : MapsTo h (markedDisk (-(μ:ℂ)) (μ:ℂ)) targetPlane)
    (hcov : IsCoveringMap (restricted h (hh.continuousOn.mono sdiff_subset) hmh))
    (hrange : pointedRangeInclusion (restricted f (hf.continuousOn.mono sdiff_subset) hmf)
      (restricted h (hh.continuousOn.mono sdiff_subset) hmh)) :
    μ ≤ max ‖a‖ ‖s‖ ∧ (max ‖a‖ ‖s‖ = μ →
      ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z => h (u*z)) disk) := by
  have op : IsOpen (markedDisk a s) :=
    isOpen_ball.sdiff ((Set.finite_singleton s).insert a).isClosed
  have hpc := disk_sdiff_isPathConnected ((Set.countable_singleton s).insert a)
  obtain ⟨g,hg,mg,eg⟩ := continuous_lift_of_range op hpc
    (hf.continuousOn.mono sdiff_subset) hmf (hh.continuousOn.mono sdiff_subset) hmh hcov hrange
  have hfn : f a ≠ f s := by simp [ha₀,hs₁]
  have has : a ≠ s := fun e => hfn (congrArg f e)
  have hcn : IsPreconnected disk := (convex_ball (0:ℂ) 1).isPreconnected
  have hpn : (μ:ℂ) ∈ disk := by
    simpa [mem_ball_zero_iff, disk, abs_of_pos hμ] using hμ1
  have hmn : -(μ:ℂ) ∈ disk := by simpa [disk,mem_ball_zero_iff] using hpn
  have hhn : h (-(μ:ℂ)) ≠ h (μ:ℂ) := by simp [hval₀,hval₁]
  have mg' : MapsTo g (markedDisk a s) disk := mg.mono_right sdiff_subset
  have hgd := holomorphic_continuous_lift isOpen_ball hcn isOpen_ball hcn op sdiff_subset
    hg mg' hf hh ha hs hfn hmn hpn hhn eg
  obtain ⟨ψ,hψ,mψ,eψ,hψa,hψs⟩ :=
    marked_lift ha hs has hgd mg' hh.continuousOn hf.continuousOn eg ha₀ hs₁ hh₀ hh₁
  refine ⟨radius_le hψ mψ ha hs hμ hμ1 hψa hψs, fun hrad => ?_⟩
  obtain ⟨u,hu,eu⟩ := rotation_of_radius_eq hψ mψ ha hs hμ hμ1 hψa hψs hrad
  exact ⟨u, hu, fun z hz => (eψ hz).symm.trans (congrArg h (eu hz))⟩

end Goldberg.TwoPoint
