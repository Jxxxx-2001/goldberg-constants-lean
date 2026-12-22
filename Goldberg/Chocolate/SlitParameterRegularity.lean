import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Goldberg.Chocolate.UnfoldedSlitNormalization
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import Goldberg.Chocolate.SlitLeftBalanceBarrier

/-! Mean-value formula for bounded real parts with almost-everywhere radial boundary limits. -/

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Filter MeasureTheory Metric Set
open scoped Topology

theorem circleAverage_eq_re_of_radial_limits {H : ℂ → ℂ} {g : ℂ → ℝ} {M : ℝ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hbound : ∀ z ∈ ball 0 1, ‖(H z).re‖ ≤ M)
    (hlim : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      Tendsto (fun r : ℝ => (H (circleMap 0 r θ)).re) (𝓝[<] (1 : ℝ)) (𝓝 (g (circleMap 0 1 θ)))) :
    Real.circleAverage g 0 1 = (H 0).re := by
  have hradius : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with r hr₀ hr₁
    exact ⟨hr₀, hr₁⟩
  have hpt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, abs_of_pos hr.1] using hr.2
  let μ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hint : Tendsto (fun r : ℝ => ∫ θ, (H (circleMap 0 r θ)).re ∂μ) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, g (circleMap 0 1 θ) ∂μ)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · filter_upwards [hradius] with r hr
      have hc : Continuous (fun θ : ℝ => (H (circleMap 0 r θ)).re) :=
        continuous_re.comp (hH.continuousOn.comp_continuous (by fun_prop [circleMap]) (hpt hr))
      exact hc.aestronglyMeasurable
    · filter_upwards [hradius] with r hr
      exact ae_of_all μ fun θ => hbound _ (hpt hr θ)
    · exact integrable_const M
    · exact hlim
  have hmean {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : Real.circleAverage (fun z => (H z).re) 0 r = (H 0).re := by
    have hclosed : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
      intro z hz
      have hsmall : |r| < 1 := by simpa only [abs_of_pos hr.1] using hr.2
      exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hsmall)
    have hc := hH.continuousOn.mono hclosed
    have hI := (hc.mono sphere_subset_closedBall).circleIntegrable (abs_nonneg r)
    have hI' : CircleIntegrable H 0 r := by simpa [abs_of_pos hr.1] using hI
    have he : Real.circleAverage H 0 r = H 0 := by
      apply circleAverage_of_differentiable_on_off_countable (s := ∅) countable_empty hc
      intro z hz
      apply hH.differentiableAt (isOpen_ball.mem_nhds (hclosed _))
      exact ball_subset_closedBall hz.1
    change Real.circleAverage (Complex.reCLM ∘ H) 0 r = _
    rw [Complex.reCLM.circleAverage_comp_comm hI', he]; rfl
  have hav : Tendsto (fun r : ℝ => Real.circleAverage (fun z => (H z).re) 0 r)
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.circleAverage g 0 1)) := by
    simpa [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity :
      (0 : ℝ) ≤ 2 * Real.pi), μ] using tendsto_const_nhds.mul hint
  exact tendsto_nhds_unique hav (tendsto_const_nhds.congr' (hradius.mono fun _ hr => (hmean hr).symm))

/-- A countable exceptional set on the circle has zero angular measure. -/
theorem ae_circleMap_not_mem_of_countable {E : Set ℂ} (hE : E.Countable) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), circleMap 0 1 θ ∉ E := by
  have h := (hE.preimage_circleMap (0 : ℂ) one_ne_zero).measure_zero (volume.restrict (Ioc 0 (2 * Real.pi)))
  exact ae_iff.mpr (by simpa only [not_not, preimage] using h)

/-- The same mean formula when ordinary limits within the disk hold
away from a countable subset of the circle. -/
theorem circleAverage_eq_re_of_boundary_limits {H : ℂ → ℂ} {g : ℂ → ℝ} {M : ℝ}
    {E : Set ℂ} (hE : E.Countable) (hH : DifferentiableOn ℂ H (ball 0 1))
    (hbound : ∀ z ∈ ball 0 1, ‖(H z).re‖ ≤ M) (hlim : ∀ ζ ∈ sphere (0 : ℂ) 1, ζ ∉ E →
      Tendsto (fun z : ℂ => (H z).re) (𝓝[ball 0 1] ζ) (𝓝 (g ζ))) :
    Real.circleAverage g 0 1 = (H 0).re := by
  apply circleAverage_eq_re_of_radial_limits hH hbound
  filter_upwards [ae_circleMap_not_mem_of_countable hE] with θ hθ
  have hcircle : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] (1 : ℝ))
      (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 θ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous (fun r : ℝ => circleMap 0 r θ) by
      fun_prop [circleMap]).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with r hr₀ hr₁
    simpa [mem_ball_zero_iff, abs_of_pos (show 0 < r from hr₀)] using hr₁
  exact (hlim _ (circleMap_mem_sphere _ zero_le_one _) hθ).comp hcircle

end BelgianChocolate.SlitHarmonicMeasure

/-! The normalized argument on the upper half-plane and its one-sided limits at nonzero real points. -/

namespace BelgianChocolate.SlitArcIndicator

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

/-- A holomorphic function on the upper half-plane with real part equal to
the principal argument divided by pi. -/
noncomputable def upperArgument (z : ℂ) : ℂ := -(Complex.I * Complex.log z) / (Real.pi : ℂ)

theorem upperArgument_re (z : ℂ) : (upperArgument z).re = z.arg / Real.pi := by
  rw [upperArgument, div_ofReal_re]; simp [Complex.mul_re, Complex.log_im]

theorem differentiableAt_upperArgument {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ upperArgument z :=
  ((differentiableAt_log (Or.inr hz.ne')).const_mul I).neg.div_const _

theorem upperArgument_between {w : ℂ} (hw : 0 < w.im) : (upperArgument w).re ∈ Ioo (0 : ℝ) 1 := by
  have harg₀ : 0 < w.arg := by
    rw [arg_of_im_pos hw]
    apply Real.arccos_pos.mpr
    apply (div_lt_one (norm_pos_iff.mpr (fun h => by simp [h] at hw))).mpr
    have hs : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [← normSq_eq_norm_sq, normSq_apply]
    by_contra! h
    have hn := mul_nonneg (sub_nonneg.mpr h) (add_nonneg ((norm_nonneg w).trans h) (norm_nonneg w))
    nlinarith [mul_pos hw hw]
  have harg₁ := arg_lt_pi_iff.mpr (Or.inr hw.ne')
  rw [upperArgument_re]; exact ⟨div_pos harg₀ Real.pi_pos, (div_lt_one Real.pi_pos).mpr harg₁⟩

/-- Real argument has an ordinary one-sided limit at every nonzero point
on the real axis approached through the upper half-plane. -/
theorem tendsto_upperArgument_re {ι : Type*} {l : Filter ι} {f : ι → ℂ} {z : ℂ}
    (ht : Tendsto f l (𝓝 z)) (him : ∀ᶠ w in l, 0 < (f w).im) (hz : 0 ≤ z.im) (hn : z ≠ 0) :
    Tendsto (fun w => (upperArgument (f w)).re) l (𝓝 (z.arg / Real.pi)) := by
  let V (w : ℂ) := Real.arccos (w.re / ‖w‖) / Real.pi
  have hv : ContinuousAt V z := (Real.continuous_arccos.continuousAt.comp
      (continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hn))).div_const _
  have he : V z = z.arg / Real.pi := by
    unfold V
    rw [arg_of_im_nonneg_of_ne_zero hz hn]
  rw [← he]
  apply Tendsto.congr' _ (hv.tendsto.comp ht)
  filter_upwards [him] with w hw
  rw [upperArgument_re, arg_of_im_pos hw]; rfl

end BelgianChocolate.SlitArcIndicator

/-! Holomorphic indicator traces for the actual upper and lower slit boundary. -/

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Set Metric Filter Bornology UpperHalfPlane
open BelgianChocolate.SlitArcIndicator BelgianChocolate.SlitBoundaryGeometry
open BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex
open scoped Topology

private theorem trace_inverse {ι : Type*} {l : Filter ι} {α : ℝ} {G : ℂ → ℂ}
    (hG : UnfoldedHalfPlaneChart α G) {g : ι → ℂ} {x : ℂ} (hx : 0 ≤ x.im)
    (hmem : ∀ᶠ z in l, 0 ≤ (g z).im) (ht : Tendsto (G ∘ g) l (𝓝 (G x))) :
    Tendsto g l (𝓝 x) := by
  have hp : G x ≠ upperBankEnd α := (hG.closed_bij.mapsTo hx).2
  have hdp : 0 < dist (G x) (upperBankEnd α) := dist_pos.mpr hp
  let εp := dist (G x) (upperBankEnd α) / 2
  have hεp : 0 < εp := half_pos hdp
  have hfar := eventually_inf_principal.mp (hG.at_infty (ball_mem_nhds _ hεp))
  obtain ⟨R, _, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp hfar
  have hbounded : ∀ᶠ z in l, g z ∈ closedBall (0 : ℂ) R := by
    filter_upwards [hmem, ht (ball_mem_nhds (G x) hεp)] with z hz hnear
    by_contra h
    have hzfar := hR h hz
    have htriangle := dist_triangle (G x) (G (g z)) (upperBankEnd α)
    change dist (G (g z)) (G x) < εp at hnear
    change dist (G (g z)) (upperBankEnd α) < εp at hzfar
    rw [dist_comm (G x) (G (g z))] at htriangle
    exact (not_lt_of_ge htriangle) (by dsimp [εp] at *; linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := (closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}) ∩ (ball x ε)ᶜ
  have hK : IsCompact K := by
    rw [show K = closedBall (0 : ℂ) R ∩ ({z : ℂ | 0 ≤ z.im} ∩ (ball x ε)ᶜ) from
      inter_assoc ..]
    exact (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const Complex.continuous_im).inter isOpen_ball.isClosed_compl)
  have hs : K ⊆ {z : ℂ | 0 ≤ z.im} := fun _ hz => hz.1.2
  have himage := (hK.image_of_continuousOn (hG.cont.mono hs)).isClosed
  have hxout : G x ∉ G '' K := by
    rintro ⟨y, hy, he⟩
    have heq := hG.closed_bij.injOn (hs hy) hx he
    exact hy.2 (heq.symm ▸ mem_ball_self hε)
  filter_upwards [hmem, hbounded, ht (himage.isOpen_compl.mem_nhds hxout)] with z hz hzr himg
  by_contra hfar'
  exact himg ⟨g z, ⟨⟨hzr, hz⟩, hfar'⟩, rfl⟩

private theorem upper_im_of_curved {z : ℂ} (hz : z ∈ MarkedRealAxis.curvedEdge) : 0 < z.im := by
  obtain ⟨θ,hθ,rfl⟩ := hz
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    Complex.exp_im, Complex.mul_I_re, neg_zero, Real.exp_zero, Complex.I_im, mul_one, one_mul]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private theorem lower_im_of_lower {z : ℂ} (hz : z ∈ lowerEdge) : z.im < 0 := by
  obtain ⟨θ,hθ,rfl⟩ := hz
  simpa [Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_sin, Real.sin_neg] using
    neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private noncomputable def halfPlaneQuotient (lower : Bool) (z : ℂ) : ℂ :=
  if lower then (z - 2) / (z + 2) else -1 / (z - 2)

private theorem halfPlaneQuotient_im_pos (lower : Bool) {z : ℂ} (hz : 0 < z.im) :
    0 < (halfPlaneQuotient lower z).im := by
  have hp : z + 2 ≠ 0 := fun h => hz.ne' (by simpa using congrArg Complex.im h)
  have hm : z - 2 ≠ 0 := fun h => hz.ne' (by simpa using congrArg Complex.im h)
  cases lower
  · have he : (halfPlaneQuotient false z).im = z.im / normSq (z-2) := by
      change ((-1 : ℂ) / (z-2)).im = _
      rw [Complex.div_im]; norm_num [Complex.sub_im, Complex.neg_im, Complex.neg_re, neg_div]
    rw [he]; exact div_pos hz (normSq_pos.mpr hm)
  · have he : (halfPlaneQuotient true z).im = 4 * z.im / normSq (z+2) := by
      change ((z-2) / (z+2)).im = _
      rw [Complex.div_im]
      norm_num [Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re]; ring
    rw [he]; exact div_pos (by positivity) (normSq_pos.mpr hp)

private theorem halfPlaneQuotient_diff (lower : Bool) {z : ℂ} (hp : z+2 ≠ 0) (hm : z-2 ≠ 0) :
    DifferentiableAt ℂ (halfPlaneQuotient lower) z := by
  cases lower
  · change DifferentiableAt ℂ (fun w : ℂ => -1 / (w-2)) z
    have hd : DifferentiableAt ℂ (fun w : ℂ => w-2) z := by fun_prop
    exact (differentiableAt_const (-1 : ℂ)).div hd hm
  · change DifferentiableAt ℂ (fun w : ℂ => (w-2) / (w+2)) z
    have hn : DifferentiableAt ℂ (fun w : ℂ => w-2) z := by fun_prop
    have hd : DifferentiableAt ℂ (fun w : ℂ => w+2) z := by fun_prop
    exact hn.div hd hp

private noncomputable def realQuotient (lower : Bool) (x : ℝ) : ℝ :=
  if lower then (x - 2) / (x + 2) else -1 / (x - 2)

private theorem halfPlaneQuotient_ofReal (lower : Bool) (x : ℝ) :
    halfPlaneQuotient lower (x : ℂ) = (realQuotient lower x : ℂ) := by
  cases lower <;> simp [halfPlaneQuotient, realQuotient]

private theorem realQuotient_ne_zero (lower : Bool) {x : ℝ} (hx : x ≠ -2) (hx' : x ≠ 2) :
    realQuotient lower x ≠ 0 := by
  cases lower
  · simpa [realQuotient] using div_ne_zero (by norm_num : (-1:ℝ) ≠ 0) (sub_ne_zero.mpr hx')
  · simpa [realQuotient] using div_ne_zero (sub_ne_zero.mpr hx')
      (by intro h; apply hx; linarith : x+2 ≠ 0)

private def side (lower : Bool) : Set ℂ :=
  if lower then lowerEdge else MarkedRealAxis.curvedEdge

private theorem side_iff_quotient_neg (lower : Bool) {α : ℝ} {G : ℂ → ℂ}
    (hbank : ∀ x : ℝ, x < -2 → ∃ y ∈ Ioo (-1 : ℝ) 0, folding α (G (x : ℂ)) = (y : ℂ))
    (hlower : ∀ x ∈ Ioo (-2 : ℝ) 2, ‖folding α (G (x : ℂ))‖ = 1 ∧ (folding α (G (x : ℂ))).im < 0)
    (hupper : ∀ x : ℝ, 2 < x → folding α (G (x : ℂ)) ∈ MarkedRealAxis.curvedEdge)
    {x : ℝ} (hx : x ≠ -2) (hx' : x ≠ 2)
    (hboundary : folding α (G (x : ℂ)) ∈ frontier radialDomain ∪ negativeSlit α) :
    folding α (G (x : ℂ)) ∈ side lower ↔ realQuotient lower x < 0 := by
  rcases lt_or_gt_of_ne hx with hleft | hleft
  · obtain ⟨y, _, hy⟩ := hbank x hleft
    rw [hy]
    cases lower
    · exact iff_of_false (fun h => (upper_im_of_curved h).ne' (ofReal_im y)) (not_lt_of_ge
        (div_nonneg_of_nonpos (by norm_num) (by linarith) : 0 ≤ realQuotient false x))
    · exact iff_of_false (fun h => (lower_im_of_lower h).ne (ofReal_im y)) (not_lt_of_ge
        (div_nonneg_of_nonpos (by linarith) (by linarith) : 0 ≤ realQuotient true x))
  · rcases lt_or_gt_of_ne hx' with hright | hright
    · have him := (hlower x ⟨hleft, hright⟩).2
      have hml : folding α (G (x : ℂ)) ∈ lowerEdge := by
        rw [frontier_radialDomain] at hboundary
        rcases hboundary with ((he | hu) | hl) | hb
        · rcases he with he | he
          · simp [he] at him
          · have he' : folding α (G (x : ℂ)) = -1 := he
            simp [he'] at him
        · exact ((upper_im_of_curved hu).not_gt him).elim
        · exact hl
        · exact (him.ne hb.1).elim
      cases lower
      · exact iff_of_false (fun h => (upper_im_of_curved h).not_gt him) (not_lt_of_ge
          (div_nonneg_of_nonpos (by norm_num) (by linarith) : 0 ≤ realQuotient false x))
      · exact iff_of_true hml (div_neg_of_neg_of_pos (by linarith) (by linarith))
    · have hmu := hupper x hright
      cases lower
      · exact iff_of_true hmu (div_neg_of_neg_of_pos (by norm_num) (by linarith))
      · exact iff_of_false (fun h => (upper_im_of_curved hmu).not_gt (lower_im_of_lower h))
          (not_lt_of_ge (div_nonneg (by linarith) (by linarith) : 0 ≤ realQuotient true x))

private theorem exists_side_indicator (lower : Bool) {α : ℝ}
    (hl : -1 < α) (hr : α < 0) {F : ℂ → ℂ} (hF : CenteredUnfoldedChart α F) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, (H z).re ∈ Ioo 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, folding α (F z) ∉ ({1,-1} : Set ℂ) → Tendsto (fun w => (H w).re) (𝓝[ball 0 1] z)
          (𝓝 ((side lower).indicator (fun _ => (1 : ℝ)) (folding α (F z)))) := by
  classical
  obtain ⟨G,hG,hQ,hR,hbank,hlower,hupper⟩ := exists_normalized_physical_chart hl hr
  let V := Function.invFunOn G upperHalfPlaneSet
  let T := V ∘ F
  have holoV : DifferentiableOn ℂ V (unfoldedDomain α) := by
    rw [← hG.interior_bij.image_eq]
    exact DifferentiableOn.invFunOn hG.holo (isOpen_lt continuous_const Complex.continuous_im)
      hG.interior_bij.injOn
  have holoT := holoV.comp hF.holomorphic hF.interior_bij.mapsTo
  have himT (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 0 < (T z).im :=
    hG.interior_bij.surjOn.mapsTo_invFunOn (hF.interior_bij.mapsTo hz)
  let Q := halfPlaneQuotient lower
  have hp {z : ℂ} (hz : 0 < z.im) : z + 2 ≠ 0 := by
    intro he
    exact hz.ne' (by simpa using congrArg Complex.im he)
  have hm {z : ℂ} (hz : 0 < z.im) : z - 2 ≠ 0 := by
    intro he
    exact hz.ne' (by simpa using congrArg Complex.im he)
  let H := upperArgument ∘ Q ∘ T
  have holoH : DifferentiableOn ℂ H (ball 0 1) := by
    intro z hz
    have hdiff := halfPlaneQuotient_diff lower (hp (himT z hz)) (hm (himT z hz))
    apply DifferentiableAt.differentiableWithinAt
    exact ((differentiableAt_upperArgument (halfPlaneQuotient_im_pos lower (himT z hz))).comp
      (T z) hdiff).comp z (holoT.differentiableAt (isOpen_ball.mem_nhds hz))
  refine ⟨H, holoH, fun z hz => upperArgument_between (halfPlaneQuotient_im_pos lower (himT z hz)), ?_⟩
  intro z hz hends
  have hfront := hF.frontier_bij.mapsTo hz
  have hne : F z ≠ upperBankEnd α := by
    intro he
    apply hends
    rw [he, folding_upperBankEnd hl hr]; simp
  obtain ⟨x, hx⟩ := hG.real_prevertex hfront hne
  have hx₀ : x ≠ -2 := by
    rintro rfl
    apply hends
    rw [← hx, show ((-2 : ℝ) : ℂ) = -2 by norm_num, hQ, folding_lowerBankEnd hl hr]
    simp
  have hx₁ : x ≠ 2 := by
    rintro rfl
    apply hends
    rw [← hx, show ((2 : ℝ) : ℂ) = 2 by norm_num, hR, folding_rightEnd hl hr]
    simp
  have hFtrace : Tendsto F (𝓝[ball 0 1] z) (𝓝 (F z)) :=
    (hF.closed_continuous z (sphere_subset_closedBall hz)).mono ball_subset_closedBall
  have hGT : Tendsto (G ∘ T) (𝓝[ball 0 1] z) (𝓝 (G (x : ℂ))) := by
    rw [hx]
    apply hFtrace.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hG.interior_bij.surjOn.rightInvOn_invFunOn (hF.interior_bij.mapsTo hw)).symm
  have hTtrace := trace_inverse hG (show 0 ≤ (x : ℂ).im by simp)
    (Filter.mem_of_superset self_mem_nhdsWithin fun w hw => (himT w hw).le) hGT
  have hqdiff := halfPlaneQuotient_diff lower
    (z := (x : ℂ)) (by exact_mod_cast (by intro h; apply hx₀; linarith : x+2 ≠ 0))
    (by exact_mod_cast sub_ne_zero.mpr hx₁)
  have hqtrace : Tendsto (Q ∘ T) (𝓝[ball 0 1] z) (𝓝 (Q (x : ℂ))) := hqdiff.continuousAt.tendsto.comp hTtrace
  have hqreal : Q (x : ℂ) = (realQuotient lower x : ℂ) := halfPlaneQuotient_ofReal lower x
  have hn := realQuotient_ne_zero lower hx₀ hx₁
  have hArg := tendsto_upperArgument_re hqtrace
    (Filter.mem_of_superset self_mem_nhdsWithin fun w hw => halfPlaneQuotient_im_pos lower (himT w hw))
    (by rw [hqreal]; simp)
    (by rw [hqreal]; exact_mod_cast hn)
  have hboundary : folding α (G (x : ℂ)) ∈ frontier radialDomain ∪ negativeSlit α := by
    rw [hx, ← hF.physical_boundary_image hl hr]; exact mem_image_of_mem (folding α ∘ F) hz
  have hiff := side_iff_quotient_neg lower hbank hlower hupper hx₀ hx₁ hboundary
  rw [hx] at hiff
  by_cases hs : folding α (F z) ∈ side lower
  · rw [Set.indicator_of_mem hs]
    rwa [hqreal, arg_ofReal_of_neg (hiff.mp hs), div_self Real.pi_ne_zero] at hArg
  · rw [Set.indicator_of_notMem hs]
    rwa [hqreal, arg_ofReal_of_nonneg (le_of_not_gt (fun h => hs (hiff.mpr h))), zero_div] at hArg

/-- The upper boundary mass of a folded slit chart is the real trace of a
holomorphic function with real part strictly between zero and one. -/
theorem exists_upper_indicator {α : ℝ} (hl : -1 < α) (hr : α < 0) {F : ℂ → ℂ}
    (hF : CenteredUnfoldedChart α F) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, (H z).re ∈ Ioo 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, folding α (F z) ∉ ({1,-1} : Set ℂ) → Tendsto (fun w => (H w).re) (𝓝[ball 0 1] z)
          (𝓝 (MarkedRealAxis.curvedEdge.indicator (fun _ => (1 : ℝ)) (folding α (F z)))) :=
  exists_side_indicator false hl hr hF

/-- The lower boundary mass of a folded slit chart is the real trace of a
holomorphic function with real part strictly between zero and one. -/
theorem exists_lower_indicator {α : ℝ} (hl : -1 < α) (hr : α < 0) {F : ℂ → ℂ}
    (hF : CenteredUnfoldedChart α F) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, (H z).re ∈ Ioo 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, folding α (F z) ∉ ({1,-1} : Set ℂ) → Tendsto (fun w => (H w).re) (𝓝[ball 0 1] z)
          (𝓝 (lowerEdge.indicator (fun _ => (1 : ℝ)) (folding α (F z)))) :=
  exists_side_indicator true hl hr hF

end BelgianChocolate.SlitHarmonicMeasure

section SlitMassContinuity

open Complex Metric Set Filter
open scoped Topology

namespace BelgianChocolate.SlitHarmonicMeasure

/-- The moving-tip estimate gives a two-sided modulus on the open parameter interval. -/
theorem continuousOn_of_slit_modulus {f : ℝ → ℝ} (h : ∀ x ∈ Ioo (-1 : ℝ) 0, ∀ y ∈ Ioo (-1 : ℝ) 0, x < y →
      0 ≤ f x - f y ∧ f x - f y ≤ 2*Real.sqrt (y-x)/(Real.sqrt (y-x)+Real.sqrt (-y))) :
    ContinuousOn f (Ioo (-1 : ℝ) 0) := by
  intro x hx
  let u := fun y : ℝ => Real.sqrt |y-x|
  let v := fun y : ℝ => Real.sqrt (-max x y)
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hd : u x + v x ≠ 0 := by simp [u,v,(Real.sqrt_pos.2 (neg_pos.2 hx.2)).ne']
  have hc := (((continuous_const (y := (2 : ℝ))).mul hu).continuousAt (x := x)).div
    ((hu.add hv).continuousAt) hd
  have hzero : Tendsto (fun y => 2*u y/(u y+v y)) (𝓝[Ioo (-1 : ℝ) 0] x) (𝓝 0) := by
    have hft : Tendsto (fun y => 2*u y/(u y+v y)) (𝓝[Ioo (-1 : ℝ) 0] x) (𝓝 (2*u x/(u x+v x))) := hc.continuousWithinAt.tendsto
    simpa only [show 2*u x/(u x+v x)=0 by simp [u]] using hft
  apply (tendsto_iff_dist_tendsto_zero).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · obtain ⟨hn,hm⟩ := h y hy x hx hlt
    simpa [Real.dist_eq,abs_of_nonneg hn,u,v,abs_of_neg (sub_neg.2 hlt), max_eq_left hlt.le,neg_sub] using hm
  · simp [u]
  · obtain ⟨hn,hm⟩ := h x hx y hy hgt
    rw [dist_comm,Real.dist_eq,abs_of_nonneg hn]
    simpa [u,v,abs_of_pos (sub_pos.2 hgt),max_eq_right hgt.le] using hm

end BelgianChocolate.SlitHarmonicMeasure

end SlitMassContinuity

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Metric Set MeasureTheory Filter
open BelgianChocolate.SlitBoundaryGeometry BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A transfer of the disk harmonic extension to the enlarged slit. Its boundary
average splits into the new outer-side mass and a positive contribution on the added cut. -/
theorem mass_outer_transfer {α β : ℝ} {A B G H : ℂ → ℂ} {E : Set ℂ} (hl : -1 < α) (hab : α < β) (hr : β < 0)
    (ha : CenteredUnfoldedChart α A) (hb : CenteredUnfoldedChart β B)
    (hE : MeasurableSet E) (hout : E ⊆ frontier radialDomain)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hc : ContinuousOn G (closedBall 0 1))
    (hg : MapsTo G (ball 0 1) (ball 0 1)) (hgc : MapsTo G (closedBall 0 1) (closedBall 0 1)) (hg0 : G 0 = 0)
    (hid : ∀ z ∈ closedBall (0 : ℂ) 1, folding α (A (G z)) = folding β (B z))
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hbnd : ∀ z ∈ ball (0 : ℂ) 1, (H z).re ∈ Ioo (0 : ℝ) 1)
    (hlim : ∀ z ∈ sphere (0 : ℂ) 1, folding α (A z) ∉ ({1,-1} : Set ℂ) →
      Tendsto (fun w => (H w).re) (𝓝[ball 0 1] z) (𝓝 (E.indicator (fun _ => (1 : ℝ)) (folding α (A z))))) :
    mass β B E < mass α A E ∧
    mass α A E - mass β B E ≤ 2*Real.sqrt (β-α)/(Real.sqrt (β-α)+Real.sqrt (-β)) := by
  classical
  let D := ball (0 : ℂ) 1
  let P := folding β ∘ B
  let I := fun z : ℂ => E.indicator (fun _ => (1 : ℝ)) (P z)
  let K := D.indicator (fun w : ℂ => (H w).re)
  let k := K ∘ G
  let J := {w : ℂ | w.im = 0 ∧ α ≤ w.re ∧ w.re ≤ β}
  let O := {w : ℂ | w.im = 0 ∧ α < w.re ∧ w.re < β}
  have kbd (w : ℂ) : K w ∈ Icc (0 : ℝ) 1 := by
    by_cases hw : w ∈ D
    · simpa [K, hw] using Set.Ioo_subset_Icc_self (hbnd w hw)
    · simp [K, hw]
  have gout {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hi : G z ∈ D) : P z ∈ candidateSlit α := by
    change folding β (B z) ∈ candidateSlit α
    rw [← hid z (sphere_subset_closedBall hz)]; exact ha.folded_interior.2.2.mapsTo hi
  have hbdy {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : P z ∈ frontier radialDomain ∪ negativeSlit β :=
    hb.physical_boundary_image (hl.trans hab) hr ▸ mem_image_of_mem _ hz
  have int_not_fr {w : ℂ} (hw : w ∈ radialDomain) : w ∉ frontier radialDomain :=
    fun hf => hf.2 (isOpen_radialDomain.interior_eq.symm ▸ hw)
  have gseg {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hi : G z ∈ D) : P z ∈ J := by
    have hw := gout hz hi
    have hs := (hbdy hz).resolve_left (int_not_fr hw.1)
    exact ⟨hs.1, le_of_not_ge (fun hh => hw.2 ⟨hs.1,hs.2.1,hh⟩), hs.2.2⟩
  have goint {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (ho : P z ∈ O) : G z ∈ D := by
    by_contra hn
    have hsp : G z ∈ sphere (0 : ℂ) 1 := mem_sphere.mpr
      ((mem_closedBall.mp (hgc (sphere_subset_closedBall hz))).antisymm (not_lt.mp hn))
    have hbd : P z ∈ frontier radialDomain ∪ negativeSlit α := by
      rw [← ha.physical_boundary_image hl (hab.trans hr)]
      exact ⟨G z,hsp,hid z (sphere_subset_closedBall hz)⟩
    have hrd : P z ∈ radialDomain := by
      change ‖P z‖ < radialRadius (P z)
      have hre : (((P z).re : ℝ) : ℂ) = P z := Complex.ext (by simp) (by simpa using ho.1.symm)
      rw [← hre]; simp [radialRadius, abs_of_neg (ho.2.2.trans hr)]
      linarith [ho.2.1]
    exact ho.2.1.not_ge ((hbd.resolve_left (int_not_fr hrd)).2.2)
  have exc {γ : ℝ} {F : ℂ → ℂ} (h : CenteredUnfoldedChart γ F) :
      (sphere (0 : ℂ) 1 ∩ (folding γ ∘ F) ⁻¹' ({1,-1} : Set ℂ)).Countable := by
    rw [show ({1,-1} : Set ℂ) = {1} ∪ {-1} by rfl, preimage_union, inter_union_distrib_left]
    exact ((h.finite_folded_fiber 1).union (h.finite_folded_fiber (-1))).countable
  have hnorm {z : ℂ} (hz : z ∈ D) : ‖(H z).re‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hbnd _ hz).1]; exact (hbnd _ hz).2.le
  have ma : mass α A E = (H 0).re := by
    rw [mass_eq_circleAverage ha hE]
    apply circleAverage_eq_re_of_boundary_limits (exc ha) hH (fun _ hz => hnorm hz)
    exact fun z hz he => hlim z hz (fun hh => he ⟨hz,hh⟩)
  have av : Real.circleAverage (I + k) 0 1 = (H 0).re := by
    conv_rhs => rw [← hg0]
    apply circleAverage_eq_re_of_boundary_limits (exc hb) (hH.comp hG hg) (fun _ hz => hnorm (hg hz))
    intro z hz he
    have hcz : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have htg : Tendsto G (𝓝[D] z) (𝓝[D] (G z)) :=
      ((hc z hcz).mono ball_subset_closedBall).tendsto_nhdsWithin hg
    by_cases gi : G z ∈ D
    · have hnot : P z ∉ E := fun hh => int_not_fr (gout hz gi).1 (hout hh)
      have ht := (continuous_re.continuousAt.tendsto.comp ((hH.continuousOn (G z) gi).tendsto.comp htg))
      simpa [I,k,K,gi,hnot,Function.comp_def] using ht
    · have gs : G z ∈ sphere (0 : ℂ) 1 := mem_sphere.mpr
        ((mem_closedBall.mp (hgc hcz)).antisymm (not_lt.mp gi))
      have ht := (hlim _ gs (fun hh => he ⟨hz,show folding β (B z) ∈ _ from (hid z hcz) ▸ hh⟩)).comp htg
      simpa [I,k,K,gi,Function.comp_def,hid z hcz,P] using ht
  have hK : Measurable K := (continuous_re.comp_continuousOn hH.continuousOn).measurable_piecewise
      continuous_zero.continuousOn measurableSet_ball
  have hcg : Continuous (fun θ : ℝ => G (circleMap 0 1 θ)) := hc.comp_continuous (by fun_prop [circleMap])
      (fun θ => sphere_subset_closedBall (circleMap_mem_sphere _ zero_le_one θ))
  let μ := volume.restrict (Ioc 0 (2*Real.pi))
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hkint : Integrable (fun θ => k (circleMap 0 1 θ)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hK.comp hcg.measurable).aestronglyMeasurable
    exact ae_of_all _ fun θ => by
      change ‖K (G (circleMap 0 1 θ))‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (kbd _).1]; exact (kbd _).2
  have hkc : CircleIntegrable k 0 1 := by
    rwa [CircleIntegrable,intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  have hsplit : mass α A E - mass β B E = Real.circleAverage k 0 1 := by
    have hi : CircleIntegrable I 0 1 := circleIntegrable_physicalIndicator hb hE
    have mb : mass β B E = Real.circleAverage I 0 1 := mass_eq_circleAverage hb hE
    rw [ma, ← av, Real.circleAverage_add hi hkc, mb]; ring
  have kmass : 0 < Real.circleAverage k 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
    apply mul_pos (by positivity)
    apply (integral_pos_iff_support_of_nonneg (fun θ => (kbd _).1) hkint).2
    have hm := mass_added_segment_pos hl hab hr hb
    have hv : 0 < volume (angularSet β B O) := by
      by_contra! hv
      change 0 < (volume (angularSet β B O)).toReal / _ at hm
      simp [le_antisymm hv (bot_le)] at hm
    have hO : MeasurableSet O := (isClosed_eq continuous_im continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const continuous_re).measurableSet.inter
      (isOpen_lt continuous_re continuous_const).measurableSet)
    apply lt_of_lt_of_le hv
    have hs : μ (physicalAngle β B ⁻¹' O) = volume (angularSet β B O) := by
      rw [Measure.restrict_apply ((continuous_physicalAngle hb).measurable hO)]
      simp [angularSet,inter_comm]
    rw [← hs]
    apply measure_mono
    intro θ hθ
    have gi := goint (circleMap_mem_sphere _ zero_le_one θ) hθ
    exact (by simpa [k,K,gi] using (hbnd _ gi).1.ne' : k (circleMap 0 1 θ) ≠ 0)
  refine ⟨by linarith, hsplit.le.trans ?_⟩
  apply le_trans _ (mass_added_segment_le hab hr hb)
  have hJ : MeasurableSet J := (isClosed_eq continuous_im continuous_const).measurableSet.inter
    ((isClosed_le continuous_const continuous_re).measurableSet.inter
      (isClosed_le continuous_re continuous_const).measurableSet)
  rw [mass_eq_circleAverage hb hJ]
  apply Real.circleAverage_mono hkc (circleIntegrable_physicalIndicator hb hJ)
  intro z hz
  have hzs : z ∈ sphere (0 : ℂ) 1 := by simpa using hz
  by_cases gi : G z ∈ D
  · change k z ≤ J.indicator (fun _ => (1 : ℝ)) (P z)
    rw [indicator_of_mem (gseg hzs gi)]; exact (kbd _).2
  · change K (G z) ≤ J.indicator _ (P z)
    rw [show K (G z) = 0 from indicator_of_notMem gi _]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end BelgianChocolate.SlitHarmonicMeasure

/-! The inclusion of one physical slit domain in another, in their closed unfolded charts. -/

namespace BelgianChocolate.SlitBoundaryGeometry

open Complex Function Metric Set BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex

private noncomputable def transition (k : ℝ) (v : ℂ) : ℂ :=
  Complex.sqrt (v + (k : ℂ) * I) * Complex.sqrt (v - (k : ℂ) * I)

private theorem transition_continuousOn (k : ℝ) : ContinuousOn (transition k) {v : ℂ | 0 ≤ v.re} := by
  intro v hv
  have hp : 0 ≤ (v + (k : ℂ) * I).re := by simpa using hv
  have hm : 0 ≤ (v - (k : ℂ) * I).re := by simpa using hv
  have hc₁ : ContinuousAt (fun x : ℂ => x + (k : ℂ) * I) v := by fun_prop
  have hc₂ : ContinuousAt (fun x : ℂ => x - (k : ℂ) * I) v := by fun_prop
  have h₁ : ContinuousAt (fun x : ℂ => Complex.sqrt (x + (k : ℂ) * I)) v :=
    (Complex.continuousAt_sqrt (Or.inl hp)).comp
      (f := fun x : ℂ => x + (k : ℂ) * I) (g := Complex.sqrt) (x := v) hc₁
  have h₂ : ContinuousAt (fun x : ℂ => Complex.sqrt (x - (k : ℂ) * I)) v :=
    (Complex.continuousAt_sqrt (Or.inl hm)).comp
      (f := fun x : ℂ => x - (k : ℂ) * I) (g := Complex.sqrt) (x := v) hc₂
  exact (h₁.mul h₂).continuousWithinAt

private theorem transition_differentiableOn (k : ℝ) :
    DifferentiableOn ℂ (transition k) {v : ℂ | 0 < v.re} := by
  intro v hv
  have hp : v + (k : ℂ) * I ∈ slitPlane := Or.inl (by simpa using hv)
  have hm : v - (k : ℂ) * I ∈ slitPlane := Or.inl (by simpa using hv)
  have h₁ := (Complex.differentiableAt_sqrt hp).comp v
    ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) v).add (differentiableAt_const _))
  have h₂ := (Complex.differentiableAt_sqrt hm).comp v
    ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) v).sub (differentiableAt_const _))
  exact (h₁.mul h₂).differentiableWithinAt

private theorem abs_sqrt_im_lt_re {z : ℂ} (hz : 0 < z.re) :
    |z.sqrt.im| < z.sqrt.re := by
  apply (sq_lt_sq₀ (abs_nonneg _) (Complex.sqrt_re_nonneg _)).mp
  rw [sq_abs]
  have he := congrArg Complex.re (Complex.sq_sqrt z)
  rw [pow_two, Complex.mul_re] at he; nlinarith

private theorem transition_re_pos {k : ℝ} {v : ℂ} (hv : 0 < v.re) : 0 < (transition k v).re := by
  unfold transition
  let a := Complex.sqrt (v + (k : ℂ) * I)
  let b := Complex.sqrt (v - (k : ℂ) * I)
  change 0 < (a * b).re
  rw [Complex.mul_re, sub_pos]
  have ha : |a.im| < a.re := abs_sqrt_im_lt_re (by simpa using hv)
  have hb : |b.im| < b.re := abs_sqrt_im_lt_re (by simpa using hv)
  calc
    a.im * b.im ≤ |a.im * b.im| := le_abs_self _
    _ = |a.im| * |b.im| := abs_mul ..
    _ < a.re * b.re := mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)

private theorem folding_transition (α β : ℝ) (hαβ : α ≤ β) (v : ℂ) :
    folding α (transition (Real.sqrt (β - α)) v) = folding β v := by
  have hk : ((Real.sqrt (β - α) : ℝ) : ℂ) ^ 2 = (β : ℂ) - (α : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hαβ)
  rw [folding, transition, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt, folding]
  calc
    (v + (Real.sqrt (β - α) : ℂ) * I) * (v - (Real.sqrt (β - α) : ℂ) * I) + (α : ℂ) =
        v ^ 2 - (Real.sqrt (β - α) : ℂ) ^ 2 * I ^ 2 + (α : ℂ) := by ring
    _ = v ^ 2 + (β : ℂ) := by rw [hk, I_sq]; ring

/-- A closed-disk extension of the chart map induced by inclusion of slit
domains. Both old slit banks are handled by the same continuous extension. -/
structure SlitChartTransition (α β : ℝ) (F G K : ℂ → ℂ) : Prop where
  center : K 0 = 0
  holomorphic : DifferentiableOn ℂ K (ball 0 1)
  continuous : ContinuousOn K (closedBall 0 1)
  mapsInterior : MapsTo K (ball 0 1) (ball 0 1)
  mapsClosed : MapsTo K (closedBall 0 1) (closedBall 0 1)
  physical : ∀ z ∈ closedBall (0 : ℂ) 1, folding α (F (K z)) = folding β (G z)

theorem exists_slitChartTransition {α β : ℝ} (hαβ : α ≤ β) {F G : ℂ → ℂ}
    (hF : CenteredUnfoldedChart α F) (hG : CenteredUnfoldedChart β G) :
    ∃ K : ℂ → ℂ, SlitChartTransition α β F G K := by
  let T := transition (Real.sqrt (β - α))
  have hfold (v : ℂ) : folding α (T v) = folding β v := folding_transition α β hαβ v
  have hT : MapsTo T (unfoldedDomain β) (unfoldedDomain α) := by
    intro v hv
    refine ⟨transition_re_pos hv.1, ?_⟩
    rw [hfold]; exact hv.2
  have hTclosed : ContinuousOn T (closure (unfoldedDomain β)) :=
    (transition_continuousOn _).mono (closure_minimal
      (fun _ hv => hv.1.le) (isClosed_le continuous_const continuous_re))
  let H := T ∘ G
  have hH : MapsTo H (ball 0 1) (unfoldedDomain α) := hT.comp hG.interior_bij.mapsTo
  have hHclosed : MapsTo H (closedBall 0 1) (closure (unfoldedDomain α)) :=
    (hT.closure_of_continuousOn hTclosed).comp hG.closed_bij.mapsTo
  let K := invFunOn F (closedBall 0 1) ∘ H
  have hinvMap := hF.closed_bij.surjOn.mapsTo_invFunOn
  have hKclosed : MapsTo K (closedBall 0 1) (closedBall 0 1) := hinvMap.comp hHclosed
  have hinvEq (v : ℂ) (hv : v ∈ unfoldedDomain α) :
      invFunOn F (closedBall 0 1) v = invFunOn F (ball 0 1) v := by
    apply hF.closed_bij.injOn (hinvMap (subset_closure hv))
      (ball_subset_closedBall (hF.interior_bij.surjOn.mapsTo_invFunOn hv))
    rw [hF.closed_bij.surjOn.rightInvOn_invFunOn (subset_closure hv),
      hF.interior_bij.surjOn.rightInvOn_invFunOn hv]
  have hK : MapsTo K (ball 0 1) (ball 0 1) := by
    intro z hz
    change invFunOn F (closedBall 0 1) (H z) ∈ _
    rw [hinvEq _ (hH hz)]; exact hF.interior_bij.surjOn.mapsTo_invFunOn (hH hz)
  have hphys (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : folding α (F (K z)) = folding β (G z) := by
    change folding α (F (invFunOn F (closedBall 0 1) (H z))) = _
    rw [hF.closed_bij.surjOn.rightInvOn_invFunOn (hHclosed hz)]; exact hfold _
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hz : K 0 = 0 := hF.folded_interior.2.2.injOn (hK h0) h0 (by
    rw [Function.comp_apply, hphys _ (ball_subset_closedBall h0),
      hG.zero, Function.comp_apply, hF.zero, folding_unfolding, folding_unfolding])
  have hinvDiff := hF.holomorphic.invFunOn isOpen_ball hF.interior_bij.injOn
  rw [hF.interior_bij.image_eq] at hinvDiff
  have hHDiff : DifferentiableOn ℂ H (ball 0 1) := (transition_differentiableOn _).comp hG.holomorphic
      (fun z hz => (hG.interior_bij.mapsTo hz).1)
  have hKDiff : DifferentiableOn ℂ K (ball 0 1) := (hinvDiff.comp hHDiff hH).congr fun _ hz => hinvEq _ (hH hz)
  have hinvCont := hF.closed_continuous.continuousOn_invFunOn_image_of_isCompact
    (isCompact_closedBall (0 : ℂ) 1) subset_rfl hF.closed_bij.injOn (by simp)
  rw [hF.closed_bij.image_eq] at hinvCont
  exact ⟨K, hz, hKDiff, hinvCont.comp (hTclosed.comp hG.closed_continuous
    hG.closed_bij.mapsTo) hHclosed, hK, hKclosed, hphys⟩

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Set Metric BelgianChocolate.SlitBoundaryGeometry

/-- Increasing the slit strictly decreases the upper arc mass, with an
explicit two-parameter bound on the loss. -/
theorem upper_mass_variation {α β : ℝ} {A B : ℂ → ℂ} (hl : -1 < α) (hab : α < β)
    (hr : β < 0) (ha : CenteredUnfoldedChart α A) (hb : CenteredUnfoldedChart β B) :
    a β B < a α A ∧ a α A - a β B ≤ 2 * Real.sqrt (β-α)/(Real.sqrt (β-α)+Real.sqrt (-β)) := by
  obtain ⟨K,hK⟩ := exists_slitChartTransition hab.le ha hb
  obtain ⟨H,hd,hpos,hlim⟩ := exists_upper_indicator hl (hab.trans hr) ha
  exact mass_outer_transfer hl hab hr ha hb curvedEdge_measurableSet curvedEdge_subset_frontier
    hK.holomorphic hK.continuous hK.mapsInterior hK.mapsClosed hK.center hK.physical hd hpos hlim

/-- Increasing the slit strictly decreases the lower arc mass by at most the same moving-tip bound. -/
theorem lower_mass_variation {α β : ℝ} {A B : ℂ → ℂ} (hl : -1 < α) (hab : α < β)
    (hr : β < 0) (ha : CenteredUnfoldedChart α A) (hb : CenteredUnfoldedChart β B) :
    d β B < d α A ∧ d α A - d β B ≤ 2 * Real.sqrt (β-α)/(Real.sqrt (β-α)+Real.sqrt (-β)) := by
  obtain ⟨K,hK⟩ := exists_slitChartTransition hab.le ha hb
  obtain ⟨H,hd,hpos,hlim⟩ := exists_lower_indicator hl (hab.trans hr) ha
  exact mass_outer_transfer hl hab hr ha hb lowerEdge_measurableSet lowerEdge_subset_frontier
    hK.holomorphic hK.continuous hK.mapsInterior hK.mapsClosed hK.center hK.physical hd hpos hlim

end BelgianChocolate.SlitHarmonicMeasure

namespace BelgianChocolate.SlitHarmonicMeasure
open Complex Set BelgianChocolate.SlitBoundaryGeometry

/-- Continuity and strict monotonicity hold for every choice of the centered
charts throughout the slit parameter interval. -/
theorem variation_of_centered_charts {F : ℝ → ℂ → ℂ}
    (hF : ∀ α ∈ Ioo (-1 : ℝ) 0, CenteredUnfoldedChart α (F α)) :
    ContinuousOn (fun α => a α (F α)) (Ioo (-1 : ℝ) 0) ∧ ContinuousOn (fun α => b α (F α)) (Ioo (-1 : ℝ) 0) ∧
    ContinuousOn (fun α => d α (F α)) (Ioo (-1 : ℝ) 0) ∧ StrictAntiOn (fun α => a α (F α)) (Ioo (-1 : ℝ) 0) ∧
    StrictMonoOn (fun α => b α (F α)) (Ioo (-1 : ℝ) 0) ∧
    StrictAntiOn (fun α => d α (F α)) (Ioo (-1 : ℝ) 0) := by
  let S := Ioo (-1 : ℝ) 0
  have hu {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :=
    upper_mass_variation hx.1 hlt hy.2 (hF _ hx) (hF _ hy)
  have hd {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :=
    lower_mass_variation hx.1 hlt hy.2 (hF _ hx) (hF _ hy)
  have ca : ContinuousOn (fun α => a α (F α)) S := continuousOn_of_slit_modulus (fun _ hx _ hy hlt =>
      ⟨sub_nonneg.2 (hu hx hy hlt).1.le, (hu hx hy hlt).2⟩)
  have cd : ContinuousOn (fun α => d α (F α)) S := continuousOn_of_slit_modulus (fun _ hx _ hy hlt =>
      ⟨sub_nonneg.2 (hd hx hy hlt).1.le, (hd hx hy hlt).2⟩)
  have total {x : ℝ} (hx : x ∈ S) := a_add_b_add_d (hF _ hx) hx.1 hx.2
  have cb : ContinuousOn (fun α => b α (F α)) S := by
    apply ((continuousOn_const (c := (1 : ℝ))).sub (ca.add cd)).congr
    intro x hx
    change b x (F x) = 1-(a x (F x)+d x (F x)); linarith [total hx]
  refine ⟨ca,cb,cd,fun _ hx _ hy hlt => (hu hx hy hlt).1,?_,fun _ hx _ hy hlt => (hd hx hy hlt).1⟩
  intro x hx y hy hlt
  dsimp; linarith [total hx,total hy,(hu hx hy hlt).1,(hd hx hy hlt).1]

end BelgianChocolate.SlitHarmonicMeasure
