import Goldberg.Monodromy.OuterLift
import Goldberg.Monodromy.TwoPointInput
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex

/-! Positive radial loops and the actual modular strip lift. -/
noncomputable section
set_option maxHeartbeats 900000
namespace Goldberg.Outer
open Set UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio
open scoped Topology

theorem strip_char (z : ℂ) :
    z ∈ strip ↔ Real.log 0.0255 < z.re ∧ z.re < 0 := by
  change 0.0255 < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < 1 ↔ _
  rw [Complex.norm_exp, Real.log_lt_iff_lt_exp (by norm_num), Real.exp_lt_one_iff]

theorem strip_convex : Convex ℝ strip := by
  have e : strip = {z : ℂ | Real.log 0.0255 < z.re} ∩ {z : ℂ | z.re < 0} :=
    Set.ext strip_char
  rw [e]
  exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

def shift : C(strip,strip) :=
  ⟨fun z => ⟨z.val + period,(strip_add_iff _).2 z.property⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

def vertical (w : strip) : C(unitInterval,strip) where
  toFun t := ⟨w.val + (t.val:ℂ) * period, by
    rw [strip_char]
    simpa [period, Complex.mul_re] using (strip_char w.val).1 w.property⟩
  continuous_toFun := (continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).subtype_mk _

@[simp] theorem vertical_zero (w : strip) : vertical w 0 = w := by
  apply Subtype.ext
  simp [vertical]

@[simp] theorem vertical_one (w : strip) : vertical w 1 = shift w := by
  apply Subtype.ext
  simp [vertical,shift]

variable {f : ℂ → ℂ}

/-- The only analytic assumptions required of a competitor in this section. -/
structure Exterior (f : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ f ann
  maps : MapsTo f ann ({0,1}ᶜ : Set ℂ)

theorem exterior (hd : DifferentiableOn ℂ f disk) (hr : radius f ≤ 0.0255) : Exterior f := by
  have sub : ann ⊆ disk := fun _ hz => mem_disk.mpr hz.2
  refine ⟨hd.mono sub, ?_⟩
  intro z hz he
  have hm : z ∈ marked f := ⟨sub hz,he⟩
  exact hz.1.not_ge ((le_radius hm).trans hr)

def Exterior.map (hf : Exterior f) : C(strip, Omega) where
  toFun z := ⟨f (Complex.exp z), hf.maps z.property⟩
  continuous_toFun := by
    have ht : MapsTo Complex.exp strip ann := fun _ hz => hz
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hf.holo.continuousOn.comp Complex.continuous_exp.continuousOn ht)).subtype_mk _

theorem Exterior.map_shift (hf : Exterior f) (z : strip) : hf.map (shift z) = hf.map z := by
  apply Subtype.ext
  change f (Complex.exp (z.val + period)) = f (Complex.exp z.val)
  rw [show period = 2*Real.pi*Complex.I from rfl, Complex.exp_periodic]

def Exterior.loop (hf : Exterior f) (w : strip) : Path (hf.map w) (hf.map w) :=
  ⟨hf.map.comp (vertical w), by simp, by simp [hf.map_shift]⟩

/-- Every point of the fiber determines the same annular map after projection. -/
theorem Exterior.strip_lift (hf : Exterior f) (w : strip)
    (e : lambdaPunctured ⁻¹' {hf.map w}) :
    ∃ H : C(strip,ℍ), H w = e ∧ lambdaPunctured ∘ H = hf.map ∧
      ∀ z, H (shift z) = TwoPoint.liftLabel e (TwoPoint.classOf (hf.loop w)) • H z := by
  let : ContractibleSpace strip := strip_convex.contractibleSpace ⟨_,w.property⟩
  let : LocallyPathConnectedSpace strip := strip_open.locallyPathConnectedSpace
  obtain ⟨H,⟨h0,hH⟩,_⟩ := lambdaPunctured_isCoveringMap.existsUnique_continuousMap_lifts
      hf.map w e.val e.property
  let g := TwoPoint.liftLabel e (TwoPoint.classOf (hf.loop w))
  have h1 : g • H w = H (shift w) := by
    rw [h0]
    change (lambdaPunctured_quotientCovering.fundamentalGroupToMulOpposite e
      (TwoPoint.classOf (hf.loop w))).unop • e.val = _
    rw [lambdaPunctured_quotientCovering.unop_fundamentalGroupToMulOpposite_smul]
    have he : lambdaPunctured ∘ H.comp (vertical w) = hf.loop w := by
      funext t
      exact congrFun hH (vertical w t)
    have ho : H.comp (vertical w) 0 = e.val := by simp [h0]
    exact (lambdaPunctured_isCoveringMap.monodromy_eq_apply_one
      (γ := hf.loop w) (Γ := H.comp (vertical w)) he ho).trans (by simp)
  let V : C(strip,ℍ) := ⟨fun z => g • H z,
    (lambdaPunctured_quotientCovering.continuous_const_smul g).comp H.continuous⟩
  have hV : lambdaPunctured ∘ V = hf.map := by
    funext z
    change lambdaPunctured (g • H z) = _
    rw [lambdaPunctured_quotientCovering.map_smul]
    exact congrFun hH z
  have hS : lambdaPunctured ∘ H.comp shift = hf.map := by
    funext z
    exact (congrFun hH (shift z)).trans (hf.map_shift z)
  have heq := lambdaPunctured_isCoveringMap.existsUnique_continuousMap_lifts hf.map w
    (H (shift w)) (show lambdaPunctured (H (shift w)) = hf.map w from congrFun hS w)
  have he' : H.comp shift = V := heq.unique ⟨rfl,hS⟩ ⟨h1,hV⟩
  exact ⟨H,h0,hH,fun z => DFunLike.congr_fun he' z⟩

def complexLift (H : C(strip,ℍ)) (z : ℂ) : ℂ :=
  open Classical in if hz : z ∈ strip then H ⟨z,hz⟩ else 0

@[simp] theorem complexLift_apply (H : C(strip,ℍ)) (z : strip) :
    complexLift H z = H z := by simp [complexLift,z.property]

theorem Exterior.holomorphic (hf : Exterior f) {H : C(strip,ℍ)}
    (hH : lambdaPunctured ∘ H = hf.map) :
    ∀ z ∈ strip, DifferentiableAt ℂ (complexLift H) z := by
  have hcont : ContinuousOn (complexLift H) strip := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (UpperHalfPlane.continuous_coe.comp H.continuous).congr (fun z => (complexLift_apply H z).symm)
  intro z hz
  have hnh := strip_open.mem_nhds hz
  let P := lambdaRatio ∘ ofComplex
  have hd : DifferentiableOn ℂ P upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  have hm : complexLift H z ∈ upperHalfPlaneSet := by
    rw [complexLift_apply H ⟨z,hz⟩]
    exact (H _).im_pos
  have hn : deriv P (complexLift H z) ≠ 0 := by
    rw [complexLift_apply H ⟨z,hz⟩]
    exact lambdaRatio_deriv_ne_zero _
  have he : P ∘ complexLift H =ᶠ[𝓝 z] f ∘ Complex.exp := by
    filter_upwards [hnh] with u hu
    simp only [P,Function.comp_apply,complexLift_apply H ⟨u,hu⟩,ofComplex_apply]
    exact congrArg Subtype.val (congrFun hH ⟨u,hu⟩)
  have hg := (hf.holo.differentiableAt (ann_open.mem_nhds
    (show Complex.exp z ∈ ann from hz))).hasDerivAt.comp z (Complex.hasDerivAt_exp z)
  exact (HasDerivAt.of_comp_left (hcont.continuousAt hnh)
    (hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hm)).hasDerivAt hg hn he).differentiableAt

end Goldberg.Outer
