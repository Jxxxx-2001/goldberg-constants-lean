import Goldberg.Monodromy.OuterLiftStrip

/-! Continue a specified modular sheet onto a convex part of the logarithmic
disk that misses the marked points. -/
noncomputable section
namespace Goldberg.Outer
open Set UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio
open scoped Topology
set_option maxHeartbeats 850000

def band (x y : ℝ) : Set ℂ := {z | z.re < 0 ∧ x < z.im ∧ z.im < y}

theorem band_open (x y : ℝ) : IsOpen (band x y) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem band_convex (x y : ℝ) : Convex ℝ (band x y) :=
  (convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

theorem exp_band {x y : ℝ} {z : ℂ} (hz : z ∈ band x y) : Complex.exp z ∈ disk := by
  rw [mem_disk,Complex.norm_exp,Real.exp_lt_one_iff]
  exact hz.1

def Clear (f : ℂ → ℂ) (x y : ℝ) : Prop :=
  ∀ z ∈ band x y, Complex.exp z ∉ marked f

theorem extend {f : ℂ → ℂ} {hf : Exterior f} {H : C(strip,ℍ)}
    (hH : lambdaPunctured ∘ H = hf.map) (hd : DifferentiableOn ℂ f disk)
    {x y : ℝ} (h : Clear f x y) {w : strip} (hw : w.val ∈ band x y) :
    ∃ U : ℂ → ℂ, (∀ z ∈ band x y, DifferentiableAt ℂ U z) ∧
      (∀ z ∈ band x y, 0 < (U z).im) ∧
      ∀ z : strip, z.val ∈ band x y → U z = H z := by
  classical
  let s := band x y
  have ho : IsOpen s := band_open _ _
  have hc : Convex ℝ s := band_convex _ _
  let : ContractibleSpace s := hc.contractibleSpace ⟨_,hw⟩
  let : LocallyPathConnectedSpace s := ho.locallyPathConnectedSpace
  have hd' (z : ℂ) (hz : z ∈ s) : DifferentiableAt ℂ (f ∘ Complex.exp) z :=
    (hd.differentiableAt (disk_open.mem_nhds (exp_band hz))).comp z Complex.differentiableAt_exp
  have hm : MapsTo (f ∘ Complex.exp) s ({0,1}ᶜ : Set ℂ) := fun z hz he => h z hz ⟨exp_band hz,he⟩
  let F : C(s,Omega) := ⟨fun z => ⟨f (Complex.exp z),hm z.property⟩,
    (show ContinuousOn (f ∘ Complex.exp) s from
      fun z hz => (hd' z hz).continuousAt.continuousWithinAt).mapsToRestrict hm⟩
  obtain ⟨V,⟨hV₀,hV⟩,_⟩ := lambdaPunctured_isCoveringMap.existsUnique_continuousMap_lifts
    F ⟨w,hw⟩ (H w) (congrFun hH w)
  let U (z : ℂ) : ℂ := if hz : z ∈ s then V ⟨z,hz⟩ else 0
  have hu (z : s) : U z = V z := by simp [U,z.property]
  have hcont : ContinuousOn U s := continuousOn_iff_continuous_domRestrict.mpr
    ((UpperHalfPlane.continuous_coe.comp V.continuous).congr (fun z => (hu z).symm))
  refine ⟨U,?_,?_,?_⟩
  · intro z hz
    have hnh := ho.mem_nhds hz
    let P := lambdaRatio ∘ ofComplex
    have hP : DifferentiableOn ℂ P upperHalfPlaneSet :=
      UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
    have hup : U z ∈ upperHalfPlaneSet := by
      rw [hu ⟨z,hz⟩]
      exact (V _).im_pos
    have hn : deriv P (U z) ≠ 0 := by
      rw [hu ⟨z,hz⟩]
      exact lambdaRatio_deriv_ne_zero _
    have he : P ∘ U =ᶠ[𝓝 z] f ∘ Complex.exp := by
      filter_upwards [hnh] with u hu'
      simp only [P,Function.comp_apply,hu ⟨u,hu'⟩,ofComplex_apply]
      exact congrArg Subtype.val (congrFun hV ⟨u,hu'⟩)
    exact (HasDerivAt.of_comp_left (hcont.continuousAt hnh)
      (hP.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hup)).hasDerivAt
      (hd' z hz).hasDerivAt hn he).differentiableAt
  · intro z hz
    rw [hu ⟨z,hz⟩]
    exact (V _).im_pos
  · let T := strip ∩ s
    let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
      (strip_convex.inter hc).isPreconnected
    let i : T → strip := fun z => ⟨z,z.property.1⟩
    let j : T → s := fun z => ⟨z,z.property.2⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have he := lambdaPunctured_isCoveringMap.eq_of_comp_eq (V.continuous.comp hj)
      (H.continuous.comp hi) (by
        funext z
        exact (congrFun hV (j z)).trans (congrFun hH (i z)).symm)
      (⟨w,w.property,hw⟩ : T) hV₀
    intro z hz
    rw [hu ⟨z,hz⟩]
    exact congrArg (fun τ : ℍ => (τ : ℂ)) (congrFun he ⟨z,z.property,hz⟩)

end Goldberg.Outer
