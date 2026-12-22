import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Goldberg.Chocolate.UnfoldedSlitChart
import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
import Mathlib.Analysis.SpecificLimits.RCLike

/-! Boundary order on a straight real arc of a holomorphic upper half-plane
map. The vertical difference quotients are nonnegative at real boundary values. -/
namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Filter Topology

theorem monotoneOn_real_boundary {g : ℂ → ℂ} {D : Set ℝ} (hD : IsOpen D) (hconv : Convex ℝ D)
    (hcont : ContinuousOn g {z : ℂ | 0 ≤ z.im}) (hhol : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (g z).im) (hreal : ∀ x ∈ D, (g (x : ℂ)).im = 0) :
    MonotoneOn (fun x : ℝ => (g (x : ℂ)).re) D := by
  let V : Set ℂ := Complex.re ⁻¹' D
  have hVo : IsOpen V := hD.preimage continuous_re
  have hsym : MapsTo (starRingEnd ℂ) V V := by intro z hz; simpa [V] using hz
  let G := TauCeti.schwarzReflection g
  have hG : DifferentiableOn ℂ G V := TauCeti.differentiableOn_schwarzReflection_of_symmetric hVo hsym
      (hcont.mono inter_subset_right) (hhol.mono inter_subset_right) (by
        intro z hz hzre
        have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzre])
        simpa only [he] using hreal z.re hz)
  have hagree (x : ℝ) : G (x : ℂ) = g (x : ℂ) := TauCeti.schwarzReflection_of_im_nonneg (by simp)
  have hdiff (x : ℝ) (hx : x ∈ D) : HasDerivAt G (deriv G (x : ℂ)) (x : ℂ) :=
    (hG.differentiableAt (hVo.mem_nhds (show (x : ℂ) ∈ V from hx))).hasDerivAt
  have hrealder (x : ℝ) (hx : x ∈ D) : HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) (deriv G (x : ℂ)).re x := by
    simpa only [hagree] using (hdiff x hx).real_of_complex
  apply monotoneOn_of_deriv_nonneg hconv
  · exact fun x hx ↦ (hrealder x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hrealder x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hxD := interior_subset hx
  rw [(hrealder x hxD).deriv]
  let v : ℂ → ℂ := fun t ↦ (x : ℂ) + I * t
  have hv : HasDerivAt v I 0 := by simpa [v] using (((hasDerivAt_id (0 : ℂ)).const_mul I).const_add (x : ℂ))
  have hcx : v 0 = (x : ℂ) := by simp [v]
  have hgc : HasDerivAt G (deriv G (x : ℂ)) (v 0) := hcx.symm ▸ hdiff x hxD
  have hline : HasDerivAt (fun t : ℂ ↦ -I * G (v t)) (deriv G (x : ℂ)) 0 := by
    have ke (k : ℂ) : -I * (k * I) = k := by
      calc
        _ = -(Complex.I^2) * k := by ring
        _ = k := by simp
    convert (hgc.comp 0 hv).const_mul (-I) using 1 <;> first | rfl | exact (ke _).symm
  let f : ℝ → ℝ := fun t ↦ (-I * G (v (t : ℂ))).re
  have hf : HasDerivAt f (deriv G (x : ℂ)).re 0 := hline.real_of_complex
  have hf₀ : f 0 = 0 := by simp [f, v, hagree, Complex.mul_re, hreal x hxD]
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hiv : (v (t : ℂ)).im = t := by simp [v, Complex.mul_im]
  have he : G (v (t : ℂ)) = g (v (t : ℂ)) := TauCeti.schwarzReflection_of_im_nonneg (by rw [hiv]; exact ht.le)
  have hfpos : 0 ≤ f t := by simpa [f, he, Complex.mul_re] using hpos (v (t : ℂ)) (hiv.symm ▸ ht)
  simpa [slope, hf₀, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht.le) hfpos

end BelgianChocolate.SlitBoundaryGeometry

/-! A boundary-normalized upper half-plane chart. Its prevertex order is fixed
by the nonnegative boundary derivative along the straight slit bank. -/
namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Metric Filter Topology Bornology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot

structure UnfoldedHalfPlaneChart (α : ℝ) (F : ℂ → ℂ) : Prop where
  cont : ContinuousOn F {z : ℂ | 0 ≤ z.im}
  holo : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet
  interior_bij : BijOn F UpperHalfPlane.upperHalfPlaneSet (unfoldedDomain α)
  closed_bij : BijOn F {z : ℂ | 0 ≤ z.im} (closure (unfoldedDomain α) \ {upperBankEnd α})
  boundary_bij : BijOn F {z : ℂ | z.im = 0} (frontier (unfoldedDomain α) \ {upperBankEnd α})
  at_infty : Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (upperBankEnd α))

theorem exists_unfoldedHalfPlaneChart {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    ∃ F, UnfoldedHalfPlaneChart α F := by
  have hJ := unfoldedDomain_isJordanDomain hl hr
  obtain ⟨F,hc,hd,hi,hb,hf,ht⟩ := TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier
      hJ.isOpen hJ.isConnected hJ.isBounded hJ.isJordanCurve_frontier (upperBankEnd_mem_frontier hl hr)
  exact ⟨F,hc,hd,hi,hb,hf,ht⟩

theorem UnfoldedHalfPlaneChart.real_prevertex {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F)
    {p : ℂ} (hp : p ∈ frontier (unfoldedDomain α)) (hne : p ≠ upperBankEnd α) :
    ∃ x : ℝ, F (x : ℂ) = p := by
  obtain ⟨z,hz,he⟩ := h.boundary_bij.surjOn ⟨hp,hne⟩
  exact ⟨z.re, by rw [show (z.re : ℂ) = z from Complex.ext (by simp) (by simpa using hz.symm), he]⟩

private theorem rightEnd_re_pos {α : ℝ} (hr : α < 0) : 0 < (rightEnd α).re := Real.sqrt_pos.mpr (by linarith)

private theorem zero_mem_bank {α : ℝ} (hl : -1 < α) : (0 : ℂ) ∈ range (bankPath α) := by
  rw [range_bankPath hl]; simp

private theorem rightEnd_not_bank {α : ℝ} (hl : -1 < α) (hr : α < 0) : rightEnd α ∉ range (bankPath α) := by
  rw [range_bankPath hl]; exact fun h ↦ (rightEnd_re_pos hr).ne' h.1

private theorem continuous_real_trace {F : ℂ → ℂ} (h : ContinuousOn F {z : ℂ | 0 ≤ z.im}) :
    Continuous (fun x : ℝ ↦ F (x : ℂ)) :=
  h.comp_continuous continuous_ofReal (fun _ ↦ by simp)

/-- A connected real boundary interval avoiding the lower bank end cannot
meet both the outer path and the bank segment. Infinity is the upper bank end. -/
theorem UnfoldedHalfPlaneChart.no_cross {α : ℝ} {F : ℂ → ℂ}
    (h : UnfoldedHalfPlaneChart α F) (hl : -1 < α) (hr : α < 0) {q : ℝ} (hq : F (q : ℂ) = lowerBankEnd α)
    {S : Set ℝ} (hS : IsPreconnected S) (hqS : q ∉ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hao : F (a : ℂ) ∈ range (liftedOuter hl hr)) (hbb : F (b : ℂ) ∈ range (bankPath α)) :
    False := by
  let f : ℝ → ℂ := fun t ↦ F (t : ℂ)
  have him := hS.image f (continuous_real_trace h.cont).continuousOn
  have ho : IsClosed (range (liftedOuter hl hr)) := (isCompact_range (liftedOuter hl hr).continuous).isClosed
  have hv : IsClosed (range (bankPath α)) := (isCompact_range (bankPath α).continuous).isClosed
  have hsub : f '' S ⊆ range (liftedOuter hl hr) ∪ range (bankPath α) := by
    rintro _ ⟨t,ht,rfl⟩
    have hfr := (h.boundary_bij.mapsTo (show (t : ℂ) ∈ {z : ℂ | z.im = 0} from by simp)).1
    rwa [frontier_unfoldedDomain hl hr] at hfr
  obtain ⟨w,⟨t,ht,rfl⟩,hw⟩ := isPreconnected_closed_iff.mp him _ _ ho hv hsub
    ⟨_, ⟨a,ha,rfl⟩,hao⟩ ⟨_, ⟨b,hb,rfl⟩,hbb⟩
  rw [liftedOuter_bankPath_inter] at hw
  have htR : (t : ℂ) ∈ {z : ℂ | z.im = 0} := by simp
  rcases hw with hP | hQ
  · exact (h.boundary_bij.mapsTo htR).2 hP
  · have he : (t : ℂ) = (q : ℂ) :=
      h.boundary_bij.injOn htR (by simp) (hQ.trans hq.symm)
    exact hqS ((Complex.ofReal_inj.mp he) ▸ ht)

theorem UnfoldedHalfPlaneChart.prevertex_order {α : ℝ} {F : ℂ → ℂ}
    (h : UnfoldedHalfPlaneChart α F) (hl : -1 < α) (hr : α < 0)
    {q r : ℝ} (hq : F (q : ℂ) = lowerBankEnd α) (hright : F (r : ℂ) = rightEnd α) :
    q < r := by
  have sqpos : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr (by linarith)
  have hPQ : upperBankEnd α ≠ 0 := by simp [upperBankEnd, sqpos.ne']
  have hQ0 : lowerBankEnd α ≠ 0 := by simp [lowerBankEnd, sqpos.ne']
  have hRb := rightEnd_not_bank hl hr
  have hQb : lowerBankEnd α ∈ range (bankPath α) := ⟨1,(bankPath α).target⟩
  have hRo : F (r : ℂ) ∈ range (liftedOuter hl hr) := by
    rw [hright, range_liftedOuter]; exact Or.inl ⟨0,(liftedUpper hl hr).source⟩
  have hz : (0 : ℂ) ∈ frontier (unfoldedDomain α) := by
    rw [frontier_unfoldedDomain hl hr]; exact Or.inr (zero_mem_bank hl)
  obtain ⟨m,hm⟩ := h.real_prevertex hz hPQ.symm
  have hmB : F (m : ℂ) ∈ range (bankPath α) := hm ▸ zero_mem_bank hl
  by_contra! hqr
  have hrq : r < q := lt_of_le_of_ne hqr (by
    rintro rfl
    exact hRb ((hright.symm.trans hq).symm ▸ hQb))
  have hqm : q < m := by
    by_contra! hmq
    rcases hmq.lt_or_eq with hm' | he
    · exact h.no_cross hl hr hq isPreconnected_Iio (by simp) hrq hm' hRo hmB
    · subst m; exact hQ0 (hq.symm.trans hm)
  have hbank (t : ℝ) (ht : q < t) : F (t : ℂ) ∈ range (bankPath α) := by
    have hf := (h.boundary_bij.mapsTo (show (t : ℂ) ∈ {z : ℂ | z.im = 0} from by simp)).1
    rw [frontier_unfoldedDomain hl hr] at hf
    exact hf.resolve_left fun ho ↦ h.no_cross hl hr hq isPreconnected_Ioi (by simp) ht hqm ho hmB
  let g : ℂ → ℂ := fun z ↦ Complex.I * F z
  have hmono : MonotoneOn (fun t : ℝ ↦ (g (t : ℂ)).re) (Ioi q) := by
    apply monotoneOn_real_boundary isOpen_Ioi (convex_Ioi _)
    · exact continuousOn_const.mul h.cont
    · exact h.holo.const_mul Complex.I
    · intro z hzi
      simpa [g, Complex.mul_im] using (h.interior_bij.mapsTo hzi).1.le
    · intro t ht
      have hb := hbank t ht
      rw [range_bankPath hl] at hb; simpa [g, Complex.mul_im] using hb.1
  have hrealTop : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
    tendsto_inf.mpr ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ,
      tendsto_principal.mpr (Eventually.of_forall fun _ ↦ by simp)⟩
  have hlim : Tendsto (fun t : ℝ ↦ (g (t : ℂ)).re) atTop (𝓝 ((Complex.I * upperBankEnd α).re)) :=
    (continuous_re.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (h.at_infty.comp hrealTop)
  have hineq : 0 ≤ (Complex.I * upperBankEnd α).re := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop m] with t ht
    have he := hmono hqm (hqm.trans_le ht) ht
    simpa [g, hm] using he
  simp [upperBankEnd, Complex.mul_re] at hineq; linarith

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Filter Topology Bornology

private noncomputable def affine (a b : ℝ) (z : ℂ) : ℂ := (a : ℂ)*z+(b : ℂ)

private theorem affine_im (a b : ℝ) (z : ℂ) : (affine a b z).im = a * z.im := by simp [affine, Complex.mul_im]

private theorem affine_bijOn {a b : ℝ} (ha : 0 < a) {S : Set ℂ}
    (hS : ∀ z : ℂ, affine a b z ∈ S ↔ z ∈ S) : BijOn (affine a b) S S := by
  have hne := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨fun z hz ↦ (hS z).mpr hz, fun x _ y _ h ↦ mul_left_cancel₀ hne (add_right_cancel h), ?_⟩
  intro z hz
  let w : ℂ := (z - b) / a
  have he : affine a b w = z := by dsimp [affine,w]; field_simp; ring
  exact ⟨w,(hS w).mp (he.symm ▸ hz),he⟩

theorem UnfoldedHalfPlaneChart.precomp_affine {α a b : ℝ} {F : ℂ → ℂ}
    (h : UnfoldedHalfPlaneChart α F) (ha : 0 < a) :
    UnfoldedHalfPlaneChart α (fun z ↦ F ((a : ℂ) * z + b)) := by
  have h0 := affine_bijOn (b := b) ha (S := {z : ℂ | z.im = 0}) (fun z ↦ by
    change (affine a b z).im = 0 ↔ z.im = 0
    rw [affine_im, mul_eq_zero, or_iff_right ha.ne'])
  have hle := affine_bijOn (b := b) ha (S := {z : ℂ | 0 ≤ z.im}) (fun z ↦ by
    change 0 ≤ (affine a b z).im ↔ 0 ≤ z.im
    rw [affine_im, mul_nonneg_iff_of_pos_left ha])
  have hlt := affine_bijOn (b := b) ha (S := UpperHalfPlane.upperHalfPlaneSet) (fun z ↦ by
    change 0 < (affine a b z).im ↔ 0 < z.im
    rw [affine_im, mul_pos_iff_of_pos_left ha])
  have hc : Continuous (affine a b) := by unfold affine; fun_prop
  have hd : Differentiable ℂ (affine a b) := by unfold affine; fun_prop
  refine ⟨h.cont.comp hc.continuousOn hle.mapsTo, h.holo.comp hd.differentiableOn hlt.mapsTo,
    h.interior_bij.comp hlt,h.closed_bij.comp hle,h.boundary_bij.comp h0,?_⟩
  apply h.at_infty.comp
  refine tendsto_inf.mpr ⟨?_, ?_⟩
  · exact ((tendsto_add_const_cobounded (b : ℂ)).comp
      (tendsto_mul_left_cobounded (Complex.ofReal_ne_zero.mpr ha.ne'))).mono_left inf_le_left
  · exact tendsto_principal.mpr (Filter.mem_of_superset
      (Filter.mem_inf_of_right (Filter.mem_principal_self _)) hle.mapsTo)

theorem exists_normalized_unfoldedHalfPlaneChart {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    ∃ F : ℂ → ℂ, UnfoldedHalfPlaneChart α F ∧ F (-2) = lowerBankEnd α ∧ F 2 = rightEnd α := by
  obtain ⟨F,hF⟩ := exists_unfoldedHalfPlaneChart hl hr
  obtain ⟨q,hq⟩ := hF.real_prevertex (lowerBankEnd_mem_frontier hl hr) (bankEnds_ne hl).symm
  have hRP : rightEnd α ≠ upperBankEnd α := by
    intro h
    have hh := congrArg Complex.re h
    simp [rightEnd, upperBankEnd] at hh
    linarith [Real.sqrt_pos.mpr (show 0 < 1 - α by linarith)]
  obtain ⟨r,hr'⟩ := hF.real_prevertex (rightEnd_mem_frontier hl hr) hRP
  have hqr := hF.prevertex_order hl hr hq hr'
  let a := (r-q)/4
  let b := (r+q)/2
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨fun z ↦ F ((a : ℂ)*z + b), hF.precomp_affine ha, ?_, ?_⟩
  · convert hq using 2
    dsimp [a,b]; push_cast; ring
  · convert hr' using 2
    dsimp [a,b]; push_cast; ring

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Filter Topology Bornology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot

theorem UnfoldedHalfPlaneChart.trace_top {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F) :
    Tendsto (fun t : ℝ ↦ F (t : ℂ)) atTop (𝓝 (upperBankEnd α)) :=
  h.at_infty.comp (tendsto_inf.mpr ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ,
    tendsto_principal.mpr (Eventually.of_forall fun _ ↦ by simp)⟩)

private theorem liftedUpper_lower_inter_subset {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    range (liftedUpper hl hr) ∩ range (liftedLower hl hr) ⊆ {rightEnd α} := by
  rintro _ ⟨⟨s,rfl⟩,⟨t,he⟩⟩
  obtain ⟨rfl, _⟩ := liftedUpper_lower_meet hl hr he.symm
  exact (liftedUpper hl hr).source

private theorem pos_trace_outer {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F)
    (hl : -1 < α) (hr : α < 0) {q r : ℝ} (hq : F (q : ℂ) = lowerBankEnd α)
    (hR : F (r : ℂ) = rightEnd α) {x : ℝ} (hx : q ≤ x) :
    F (x : ℂ) ∈ range (liftedOuter hl hr) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [hq]; exact ⟨1,(liftedOuter hl hr).target⟩
  have hro : F (r : ℂ) ∈ range (liftedOuter hl hr) := by
    rw [hR,range_liftedOuter]; exact Or.inl ⟨0,(liftedUpper hl hr).source⟩
  have hf := (h.boundary_bij.mapsTo (show (x : ℂ) ∈ {z : ℂ | z.im = 0} from by simp)).1
  rw [frontier_unfoldedDomain hl hr] at hf
  exact hf.resolve_right fun hb ↦ h.no_cross hl hr hq isPreconnected_Ioi (by simp)
    (h.prevertex_order hl hr hq hR) hx hro hb

private theorem no_cross_outer_arcs {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F)
    (hl : -1 < α) (hr : α < 0) {q r : ℝ} (hq : F (q : ℂ) = lowerBankEnd α)
    (hR : F (r : ℂ) = rightEnd α) {S : Set ℝ} (hs : IsPreconnected S)
    (hqs : S ⊆ Ici q) (hrs : r ∉ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (ha' : F (a : ℂ) ∈ range (liftedUpper hl hr)) (hb' : F (b : ℂ) ∈ range (liftedLower hl hr)) :
    False := by
  let f : ℝ → ℂ := fun t ↦ F (t : ℂ)
  have hc : Continuous f := h.cont.comp_continuous continuous_ofReal (fun _ ↦ by simp)
  have him := hs.image f hc.continuousOn
  have hu := (isCompact_range (liftedUpper hl hr).continuous).isClosed
  have hd := (isCompact_range (liftedLower hl hr).continuous).isClosed
  have hsub : f '' S ⊆ range (liftedUpper hl hr) ∪ range (liftedLower hl hr) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← range_liftedOuter]; exact pos_trace_outer h hl hr hq hR (hqs hx)
  obtain ⟨_,⟨t,ht,rfl⟩,hw⟩ := isPreconnected_closed_iff.mp him _ _ hu hd hsub
    ⟨_,⟨a,ha,rfl⟩,ha'⟩ ⟨_,⟨b,hb,rfl⟩,hb'⟩
  have he : F (t : ℂ) = rightEnd α := liftedUpper_lower_inter_subset hl hr hw
  have htr : (t : ℂ) = (r : ℂ) := h.boundary_bij.injOn (by simp) (by simp) (he.trans hR.symm)
  exact hrs (Complex.ofReal_inj.mp htr ▸ ht)

theorem UnfoldedHalfPlaneChart.trace_three_sides {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F)
    (hl : -1 < α) (hr : α < 0) {q r : ℝ} (hq : F (q : ℂ) = lowerBankEnd α) (hR : F (r : ℂ) = rightEnd α) :
    (∀ x : ℝ, x < q → F (x : ℂ) ∈ range (bankPath α)) ∧
    (∀ x ∈ Ioo q r, F (x : ℂ) ∈ range (liftedLower hl hr)) ∧
    (∀ x : ℝ, r < x → F (x : ℂ) ∈ range (liftedUpper hl hr)) := by
  have hqr := h.prevertex_order hl hr hq hR
  have hpos : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr (by linarith)
  have hPb : upperBankEnd α ≠ 0 := by simp [upperBankEnd,hpos.ne']
  have hQb : lowerBankEnd α ≠ 0 := by simp [lowerBankEnd,hpos.ne']
  have hzbank : (0 : ℂ) ∈ range (bankPath α) := by rw [range_bankPath hl]; simp
  have hz : (0 : ℂ) ∈ frontier (unfoldedDomain α) := by rw [frontier_unfoldedDomain hl hr]; exact Or.inr hzbank
  obtain ⟨m,hm⟩ := h.real_prevertex hz hPb.symm
  have hmB : F (m : ℂ) ∈ range (bankPath α) := hm ▸ hzbank
  have hmq : m < q := by
    by_contra! hm'
    have ho := pos_trace_outer h hl hr hq hR hm'
    have hi : F (m : ℂ) ∈ range (liftedOuter hl hr) ∩ range (bankPath α) := ⟨ho,hmB⟩
    rw [liftedOuter_bankPath_inter,hm] at hi
    rcases hi with hi | hi
    · exact hPb hi.symm
    · exact hQb (Eq.symm hi)
  constructor
  · intro x hx
    have hf := (h.boundary_bij.mapsTo (show (x : ℂ) ∈ {z : ℂ | z.im = 0} from by simp)).1
    rw [frontier_unfoldedDomain hl hr] at hf
    exact hf.resolve_left fun ho ↦ h.no_cross hl hr hq isPreconnected_Iio (by simp) hx hmq ho hmB
  constructor
  · intro x hx
    have hx' := pos_trace_outer h hl hr hq hR hx.1.le
    rw [range_liftedOuter] at hx'
    apply hx'.resolve_left
    intro hu
    apply no_cross_outer_arcs h hl hr hq hR isPreconnected_Ico
      (Ico_subset_Ici_self : Ico q r ⊆ Ici q) (by simp) ⟨hx.1.le,hx.2⟩ ⟨le_rfl,hqr⟩ hu
    rw [hq]; exact ⟨1,(liftedLower hl hr).target⟩
  · intro x hx
    have hP : upperBankEnd α ∉ range (liftedLower hl hr) := by
      rintro ⟨t,ht⟩
      have hh := liftedUpper_lower_meet hl hr ((liftedUpper hl hr).target.trans ht.symm)
      exact one_ne_zero hh.1
    have htail := h.trace_top.eventually
      ((isCompact_range (liftedLower hl hr).continuous).isClosed.isOpen_compl.mem_nhds hP)
    obtain ⟨y,hy,hyb⟩ := (htail.and (eventually_gt_atTop r)).exists
    have hy' := pos_trace_outer h hl hr hq hR (hqr.trans hyb).le
    rw [range_liftedOuter] at hy'
    have hupper := hy'.resolve_right hy
    have hx' := pos_trace_outer h hl hr hq hR (hqr.trans hx).le
    rw [range_liftedOuter] at hx'
    exact hx'.resolve_right fun hlo ↦ no_cross_outer_arcs h hl hr hq hR isPreconnected_Ioi
      (show Ioi r ⊆ Ici q from fun _ hh ↦ hqr.le.trans hh.le) (by simp) hyb hx hupper hlo

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Metric Filter Topology Bornology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex

private theorem prevertex_ne {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F)
    {x y : ℝ} (hne : x ≠ y) : F (x : ℂ) ≠ F (y : ℂ) := fun he ↦ hne <|
  Complex.ofReal_inj.mp (h.boundary_bij.injOn (by simp) (by simp) he)

theorem UnfoldedHalfPlaneChart.folded_three_sides {α : ℝ} {F : ℂ → ℂ} (h : UnfoldedHalfPlaneChart α F)
    (hl : -1 < α) (hr : α < 0) {q r : ℝ} (hq : F (q : ℂ) = lowerBankEnd α) (hR : F (r : ℂ) = rightEnd α) :
    (∀ x : ℝ, x < q → ∃ y ∈ Ioo (-1 : ℝ) 0, folding α (F (x : ℂ)) = (y : ℂ)) ∧
    (∀ x ∈ Ioo q r, ‖folding α (F (x : ℂ))‖ = 1 ∧ (folding α (F (x : ℂ))).im < 0) ∧
    (∀ x : ℝ, r < x → folding α (F (x : ℂ)) ∈ MarkedRealAxis.curvedEdge) := by
  obtain ⟨hB,hL,hU⟩ := h.trace_three_sides hl hr hq hR
  have hnP (x : ℝ) : F (x : ℂ) ≠ upperBankEnd α :=
    (h.boundary_bij.mapsTo (show (x : ℂ) ∈ {z : ℂ | z.im = 0} from by simp)).2
  constructor
  · intro x hx
    have hz : folding α (F (x : ℂ)) ∈ negativeSlit α := by
      rw [← folding_image_bankPath hl]; exact ⟨_, hB x hx,rfl⟩
    obtain ⟨him,hleft,hright⟩ := hz
    have he : folding α (F (x : ℂ)) = ((folding α (F (x : ℂ))).re : ℂ) :=
      Complex.ext (by simp) (by simpa using him)
    refine ⟨_,⟨lt_of_le_of_ne hleft ?_, hright.trans_lt hr⟩,he⟩
    intro heq
    have hneg : F (x : ℂ) ∈ folding α ⁻¹' ({-1} : Set ℂ) := by
      change folding α (F (x : ℂ)) = -1
      exact he.trans (by rw [← heq]; norm_num)
    rw [folding_neg_one_fiber hl hr] at hneg
    rcases hneg with hneg | hneg
    · exact hnP x hneg
    · exact prevertex_ne h hx.ne (hneg.trans hq.symm)
  constructor
  · intro x hx
    obtain ⟨t,ht⟩ := hL x hx
    have ht₀ : t ≠ 0 := by
      rintro rfl
      rw [(liftedLower hl hr).source] at ht
      exact prevertex_ne h hx.2.ne (ht.symm.trans hR.symm)
    have ht₁ : t ≠ 1 := by
      rintro rfl
      rw [(liftedLower hl hr).target] at ht
      exact prevertex_ne h hx.1.ne' (ht.symm.trans hq.symm)
    rw [← ht,folding_liftedLower]
    exact ⟨norm_lowerArc t, lowerArc_im_neg ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm ht₀),
      lt_of_le_of_ne (unitInterval.le_one _) ht₁⟩⟩
  · intro x hx
    obtain ⟨t,ht⟩ := hU x hx
    rw [← ht,folding_liftedUpper]
    have hm : upperArc t ∈ range upperArc := mem_range_self t
    rw [range_upperArc] at hm
    apply hm.resolve_left
    rintro (hone | hneg)
    · have h0 := upperArc_injective (hone.trans upperArc.source.symm)
      subst t; rw [(liftedUpper hl hr).source] at ht
      exact prevertex_ne h hx.ne' (ht.symm.trans hR.symm)
    · have h1 := upperArc_injective (hneg.trans upperArc.target.symm)
      subst t; rw [(liftedUpper hl hr).target] at ht
      exact hnP x ht.symm

/-- The three open sides have the fixed order used by the manuscript after applying -J. -/
theorem exists_normalized_physical_chart {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    ∃ F : ℂ → ℂ, UnfoldedHalfPlaneChart α F ∧ F (-2) = lowerBankEnd α ∧ F 2 = rightEnd α ∧
    (∀ x : ℝ, x < -2 → ∃ y ∈ Ioo (-1 : ℝ) 0, folding α (F (x : ℂ)) = (y : ℂ)) ∧
    (∀ x ∈ Ioo (-2 : ℝ) 2, ‖folding α (F (x : ℂ))‖ = 1 ∧ (folding α (F (x : ℂ))).im < 0) ∧
    (∀ x : ℝ, 2 < x → folding α (F (x : ℂ)) ∈ MarkedRealAxis.curvedEdge) := by
  obtain ⟨F,hF,hq,hr'⟩ := exists_normalized_unfoldedHalfPlaneChart hl hr
  refine ⟨F,hF,hq,hr',?_⟩
  exact hF.folded_three_sides hl hr (q := -2) (r := 2) (by simpa using hq) (by simpa using hr')

end BelgianChocolate.SlitBoundaryGeometry
