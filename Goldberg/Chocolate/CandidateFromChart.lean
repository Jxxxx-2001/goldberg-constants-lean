import Goldberg.Chocolate.SlitRadialDomain
import Goldberg.Chocolate.ModularLambdaCuspMonodromy
import Goldberg.Chocolate.SecondAnnulusMarking
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The modular cusp coordinate near the upper prime end over minus one. -/

namespace BelgianChocolate.SlitBoundaryGeometry

open Complex Filter Metric Set
open scoped Topology
open BelgianChocolate.ModularLambdaRatio

/-- The upper part of the physical radial domain. Removing the real slit does not change this sector. -/
def upperCuspSector : Set ℂ := radialDomain ∩ {w : ℂ | 0 < w.im}

/-- The inverse of the marked modular cusp coordinate, using the principal logarithm of `-w` near one. -/
noncomputable def candidateCuspTau (w : ℂ) : ℂ := -(Real.pi*I)/Complex.log (-w)

private theorem log_nonzero_in_disk {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ < 1) : Complex.log (-w) ≠ 0 := by
  have hlog := Real.log_neg (norm_pos_iff.mpr h0) hw
  intro he
  have hre := congrArg Complex.re he
  simp only [Complex.log_re, norm_neg, Complex.zero_re] at hre; linarith

private theorem upper_log_nonzero {w : ℂ} (hw : w ∈ upperCuspSector) : Complex.log (-w) ≠ 0 :=
  log_nonzero_in_disk (by rintro rfl; simpa using hw.2) (mem_ball_zero_iff.mp (radialDomain_subset_ball hw.1))

private theorem tau_coordinates {w : ℂ} (him : 0 < w.im) :
    (candidateCuspTau w).re = Real.pi*(Real.pi-w.arg) / Complex.normSq (Complex.log (-w)) ∧
    (candidateCuspTau w).im = -(Real.pi*Real.log ‖w‖) / Complex.normSq (Complex.log (-w)) ∧
    Complex.normSq (Complex.log (-w)) = (Real.log ‖w‖)^2+(w.arg-Real.pi)^2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [candidateCuspTau, Complex.div_re, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    ring
  · simp [candidateCuspTau, Complex.div_im, Complex.log_re]
  · simp [Complex.normSq_apply, Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, pow_two]

/-- On the entire upper radial domain the logarithmic inverse lies in the
open modular strip between the two marked vertical lines. -/
theorem candidateCuspTau_strip {w : ℂ} (hw : w ∈ upperCuspSector) :
    0 < (candidateCuspTau w).re ∧ (candidateCuspTau w).re < 1 ∧ 0 < (candidateCuspTau w).im := by
  have him := hw.2
  change 0 < w.im at him
  have h0 : w ≠ 0 := by rintro rfl; simp at him
  have hn : ‖w‖ < Real.exp (-Real.sqrt (w.arg*(Real.pi-w.arg))) := by
    have h := hw.1
    change ‖w‖ < radialRadius w at h
    rwa [radialRadius_eq_norm_upperPoint him, norm_upperPoint] at h
  have hlog := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h0)).mpr hn
  have hθn := Complex.arg_nonneg_iff.mpr him.le
  have hθlt := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have hb := sub_pos.mpr hθlt
  have hs := Real.sq_sqrt (mul_nonneg hθn hb.le)
  have hsq : w.arg*(Real.pi-w.arg) < (Real.log ‖w‖)^2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg (w.arg*(Real.pi-w.arg)))
      (show Real.sqrt (w.arg*(Real.pi-w.arg)) < -Real.log ‖w‖ by linarith)
    nlinarith
  have hd := Complex.normSq_pos.mpr (upper_log_nonzero hw)
  obtain ⟨hr, hi, hden⟩ := tau_coordinates him
  rw [hr, hi]
  refine ⟨div_pos (mul_pos Real.pi_pos hb) hd, (div_lt_one hd).mpr ?_, div_pos ?_ hd⟩
  · rw [hden]
    nlinarith
  · have hneg : Real.log ‖w‖ < 0 := by linarith [Real.sqrt_nonneg (w.arg*(Real.pi-w.arg))]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg Real.pi_pos hneg)

/-- The physical cusp is recovered from this strip coordinate. -/
theorem markedCusp_candidateCuspTau {w : ℂ} (h0 : w ≠ 0) : MarkedRealAxis.cusp (candidateCuspTau w) = w := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : -(Real.pi*I) / (-(Real.pi*I)/Complex.log (-w)) = Complex.log (-w) := by
    rw [div_div_eq_mul_div]
    field_simp [hπ, I_ne_zero]
  rw [MarkedRealAxis.cusp, candidateCuspTau, e, Complex.exp_log (neg_ne_zero.mpr h0), neg_neg]

/-- Along the upper approach to the physical endpoint, the modular coordinate goes to infinite height. -/
theorem candidateCuspTau_im_tendsto :
    Tendsto (fun w => (candidateCuspTau w).im) (𝓝[upperCuspSector] (-1 : ℂ)) atTop := by
  have hneg : Tendsto (fun w : ℂ => -w) (𝓝[upperCuspSector] (-1 : ℂ)) (𝓝 1) := by
    simpa using (continuous_neg.continuousAt (x := (-1 : ℂ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := upperCuspSector))
  have hlog : Tendsto (fun w : ℂ => ‖Complex.log (-w)‖) (𝓝[upperCuspSector] (-1 : ℂ)) (𝓝 0) := by
    simpa only [Complex.log_one, norm_zero, Function.comp_def] using
      (continuousAt_clog (show (1 : ℂ) ∈ slitPlane by simp)).norm.tendsto.comp hneg
  apply Filter.tendsto_atTop.2
  intro b
  let B : ℝ := |b|+2
  have hp : 0 < B := by dsimp [B]; positivity
  filter_upwards [self_mem_nhdsWithin (s := upperCuspSector),
    hlog.eventually (gt_mem_nhds (div_pos Real.pi_pos hp))] with w hw hsmall
  have hd := norm_pos_iff.mpr (upper_log_nonzero hw)
  have hbn : B < ‖candidateCuspTau w‖ := by
    rw [candidateCuspTau, norm_div, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    apply (lt_div_iff₀ hd).mpr
    linarith [(lt_div_iff₀ hp).mp hsmall]
  obtain ⟨hr, hr', hi⟩ := candidateCuspTau_strip hw
  have hnorm := Complex.norm_le_abs_re_add_abs_im (candidateCuspTau w)
  rw [abs_of_pos hr, abs_of_pos hi] at hnorm
  dsimp [B] at hbn; linarith [le_abs_self b]

/-- The actual covering projection has the required zero limit and a
positive imaginary part on the physical upper side of the split endpoint. -/
theorem cuspU_upper_sector : Tendsto cuspU (𝓝[upperCuspSector] (-1 : ℂ)) (𝓝 0) ∧
      ∀ᶠ w in 𝓝[upperCuspSector] (-1 : ℂ), 0 < (cuspU w).im := by
  let τ := fun w => UpperHalfPlane.ofComplex (candidateCuspTau w)
  have hτ {w : ℂ} (hw : w ∈ upperCuspSector) : (τ w : ℂ) = candidateCuspTau w := by
    simp [τ, UpperHalfPlane.ofComplex_apply_of_im_pos, (candidateCuspTau_strip hw).2.2]
  have hhigh : Tendsto τ (𝓝[upperCuspSector] (-1 : ℂ)) UpperHalfPlane.atImInfty := by
    apply Filter.tendsto_comap_iff.mpr
    apply candidateCuspTau_im_tendsto.congr'
    filter_upwards [self_mem_nhdsWithin (s := upperCuspSector)] with w hw
    exact (congrArg Complex.im (hτ hw)).symm
  have he {w : ℂ} (hw : w ∈ upperCuspSector) : cuspU w = lambdaRatio (τ w) := by
    have h0 : w ≠ 0 := by rintro rfl; simpa using hw.2
    rw [← cuspU_markedCusp, hτ hw, markedCusp_candidateCuspTau h0]
  constructor
  · have hq : Tendsto (fun σ : UpperHalfPlane => (cuspNomeDisc σ : ℂ))
        UpperHalfPlane.atImInfty (𝓝 0) :=
      UpperHalfPlane.qParam_tendsto_atImInfty (h := 2) (by norm_num)
    have hl := cuspLambda_hasDerivAt_zero.continuousAt.tendsto.comp (hq.comp hhigh)
    rw [cuspLambda_zero] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin (s := upperCuspSector)] with w hw
    exact (cuspLambda_nome _).trans (he hw).symm
  · filter_upwards [self_mem_nhdsWithin (s := upperCuspSector),
      hhigh.eventually CuspSectorSign.lambdaRatio_im_pos_at_cusp] with w hw hp
    rw [he hw]
    apply hp
    · change 0 < (τ w : ℂ).re
      rw [hτ hw]; exact (candidateCuspTau_strip hw).1
    · change (τ w : ℂ).re < 1
      rw [hτ hw]; exact (candidateCuspTau_strip hw).2.1

open BelgianChocolate.SlitSquareRoot

/-- An approach to the upper unfolded endpoint eventually lies above the
physical slit, where the projection tends to zero with positive imaginary
part. The physical-side condition follows from the marked unfolded limit. -/
theorem cuspU_of_unfolded_upper_endpoint {X : Type*} {l : Filter X} {Φ : X → ℂ}
    {α : ℝ} (hα : -1 < α) (hmem : ∀ᶠ z in l, Φ z ∈ candidateSlit α)
    (hP : Tendsto (fun z => unfolding α (Φ z)) l (𝓝 ((Real.sqrt (1+α) : ℂ)*I))) :
    Tendsto (fun z => cuspU (Φ z)) l (𝓝 0) ∧ ∀ᶠ z in l, 0 < (cuspU (Φ z)).im := by
  have hp : 0 < 1+α := by linarith
  have hsq : ((Real.sqrt (1+α) : ℂ))^2 = 1+(α : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  have hlim : Tendsto Φ l (𝓝 (-1)) := by
    have h := ((differentiable_folding α).continuous.tendsto _).comp hP
    have he : folding α ((Real.sqrt (1+α) : ℂ)*I) = -1 := by rw [folding, mul_pow, Complex.I_sq, hsq]; ring
    simpa only [Function.comp_def, folding_unfolding, he] using h
  have hi : ∀ᶠ z in l, 0 < (unfolding α (Φ z)).im := by
    have h := continuous_im.continuousAt.tendsto.comp hP
    exact h.eventually (lt_mem_nhds (by simpa using Real.sqrt_pos.2 hp))
  have hs : Tendsto Φ l (𝓝[upperCuspSector] (-1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    filter_upwards [hmem, hi] with z hz hzi
    have hzr := unfolding_re_pos_on_finiteSlit radialDomain_subset_ball hz
    refine ⟨hz.1, ?_⟩
    change 0 < (Φ z).im
    rw [← folding_unfolding α (Φ z), folding, pow_two, add_im, ofReal_im, add_zero, mul_im]
    nlinarith [mul_pos hzr hzi]
  exact ⟨cuspU_upper_sector.1.comp hs, hs.eventually cuspU_upper_sector.2⟩

end BelgianChocolate.SlitBoundaryGeometry

/-! Exact modular signs on the two marked boundary curves of the candidate. -/
namespace BelgianChocolate.CandidateModularBoundary
open Complex Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
open BelgianChocolate.ModularLambdaRatio

theorem lambdaRatio_real_of_re_zero (τ : ℍ) (hτ : τ.re = 0) : (lambdaRatio τ).im = 0 := by
  have hJ : J • τ = τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_J_smul]
    apply Complex.ext
    · change -τ.re = τ.re
      rw [hτ, neg_zero]
    · simp
  have h := BelgianChocolate.ModularLambdaReflection.lambdaRatio_J τ
  rw [hJ] at h
  have hi := congrArg Complex.im h
  simp only [conj_im] at hi; linarith

theorem lambdaRatio_between_of_re_zero (τ : ℍ) (hτ : τ.re = 0) :
    (lambdaRatio τ).im = 0 ∧ 0 < (lambdaRatio τ).re ∧ (lambdaRatio τ).re < 1 := by
  refine ⟨lambdaRatio_real_of_re_zero τ hτ,
    BelgianChocolate.SecondAnnulus.lambda_imaginaryAxis_between ?_ τ hτ⟩
  intro z hz
  exact (Complex.conj_eq_iff_im.mpr (lambdaRatio_real_of_re_zero z hz)).symm

theorem lambdaRatio_negative_of_re_one (τ : ℍ) (hτ : τ.re = 1) :
    (lambdaRatio τ).im = 0 ∧ (lambdaRatio τ).re < 0 := by
  let σ : ℍ := ⟨⟨0, τ.im⟩, τ.im_pos⟩
  have hσ : σ.re = 0 := rfl
  have hT : ModularGroup.T • σ = τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_smul]
    apply Complex.ext
    · simpa [σ] using hτ.symm
    · simp [σ]
  obtain ⟨him, hpos, hlt⟩ := lambdaRatio_between_of_re_zero σ hσ
  have he : lambdaRatio σ = ((lambdaRatio σ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  rw [← hT, lambdaRatio_T, he]
  have hcast : ((lambdaRatio σ).re : ℂ) / (((lambdaRatio σ).re : ℂ) - 1) =
      (((lambdaRatio σ).re / ((lambdaRatio σ).re - 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]; exact ⟨rfl, div_neg_of_pos_of_neg hpos (by linarith)⟩

theorem cuspU_marked_one_axis (τ : ℍ) (hτ : τ.re = 1) :
    (cuspU (BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ))).im = 0 ∧
      (cuspU (BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ))).re < 0 := by
  rw [cuspU_markedCusp]; exact lambdaRatio_negative_of_re_one τ hτ

end BelgianChocolate.CandidateModularBoundary

namespace BelgianChocolate.CandidateModularBoundary
open Complex Real Set
open UpperHalfPlane hiding I I_re I_im
open scoped ComplexConjugate
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.MarkedRealAxis

/-- Every point of the geometric curved edge is on the marked modular line
`re τ = 1`; this is the converse of the forward cusp parametrization. -/
theorem curvedEdge_exists_markedCusp {w : ℂ} (hw : w ∈ curvedEdge) : ∃ τ : ℍ, τ.re = 1 ∧ cusp (τ : ℂ) = w := by
  obtain ⟨θ, hθ, rfl⟩ := hw
  let a := Real.sqrt (θ * (Real.pi - θ))
  have ha : 0 < a := Real.sqrt_pos.2 (mul_pos hθ.1 (sub_pos.mpr hθ.2))
  have ha2 : a ^ 2 = θ * (Real.pi - θ) := Real.sq_sqrt (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))
  let y := θ / a
  have hy : 0 < y := div_pos hθ.1 ha
  have hd : 0 < 1 + y^2 := by positivity
  have hA : Real.pi * y / (1+y^2) = a := by
    dsimp [y]
    field_simp; nlinarith [ha2]
  have hB : Real.pi * y^2 / (1+y^2) = θ := by
    dsimp [y]
    field_simp
    rw [ha2]; ring
  let τ : ℍ := ⟨⟨1,y⟩,hy⟩
  refine ⟨τ, rfl, ?_⟩
  have hn : Complex.normSq (τ : ℂ) = 1+y^2 := by simp [τ, Complex.normSq_apply, pow_two]
  have he : -((Real.pi : ℂ) * I) / (τ : ℂ) + (Real.pi : ℂ) * I = ((-a : ℝ) : ℂ) + (θ : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.div_re, hn, τ]
      rw [neg_div, hA]
    · simp [Complex.div_im, hn, τ]
      field_simp at hB ⊢; nlinarith
  unfold cusp
  calc
    -Complex.exp _ = Complex.exp (-((Real.pi : ℂ) * I) / (τ : ℂ) + (Real.pi : ℂ) * I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
    _ = _ := by rw [he, Complex.exp_add, Complex.ofReal_exp]

theorem cuspU_curvedEdge_negative {w : ℂ} (hw : w ∈ curvedEdge) : (cuspU w).im = 0 ∧ (cuspU w).re < 0 := by
  obtain ⟨τ, hτ, rfl⟩ := curvedEdge_exists_markedCusp hw
  exact cuspU_marked_one_axis τ hτ

theorem cuspU_conj {w : ℂ} (hw : ‖w‖ < 1) : cuspU (conj w) = conj (cuspU w) := by
  unfold cuspU
  rw [← map_neg, BelgianChocolate.CuspSectorSign.cuspLambda_conj
    (by simpa only [norm_neg] using hw), map_sub, map_one]

theorem cuspU_real_interval {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    (cuspU (x : ℂ)).im = 0 ∧ cuspU (x : ℂ) ∈ ({0,1}ᶜ : Set ℂ) := by
  have hn : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨hx.1, by linarith [hx.2]⟩
  have hs := cuspU_conj hn
  simp only [conj_ofReal] at hs
  refine ⟨(Complex.conj_eq_iff_im.mp hs.symm), ?_⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨cuspU_ne_zero hn, fun h => (Complex.ofReal_ne_zero.mpr hx.2.ne) ((cuspU_eq_one_iff hn).mp h)⟩

end BelgianChocolate.CandidateModularBoundary

/-! Interior analytic data of the candidate `U ∘ Φ`, derived from its actual
univalent half-disk chart. Boundary reflection is handled separately. -/
namespace BelgianChocolate.CandidateUpperHalfDisk
open Complex Metric Set Topology BelgianChocolate.HarmonicComparison BelgianChocolate.ModularLambdaRatio

theorem cuspU_comp_differentiableOn {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ comparisonHalfDisk)
    (hm : MapsTo Φ comparisonHalfDisk (ball 0 1)) :
    DifferentiableOn ℂ (fun z => cuspU (Φ z)) comparisonHalfDisk :=
  cuspU_differentiableOn.comp hd (fun _ hz => mem_ball_zero_iff.mp (hm hz))

/-- A univalent centered half-disk chart gives exactly one simple one-point
of `U ∘ Φ` in the upper half-disk, and gives no zero there. -/
theorem cuspU_comp_upper_markings {t : ℝ} {Φ : ℂ → ℂ} (ht : 0 < t) (ht1 : t < 1)
    (hd : DifferentiableOn ℂ Φ comparisonHalfDisk) (hm : MapsTo Φ comparisonHalfDisk (ball 0 1))
    (hi : InjOn Φ comparisonHalfDisk) (hc : Φ ((t : ℂ) * I) = 0) :
    (∀ z ∈ comparisonHalfDisk, cuspU (Φ z) ≠ 0) ∧
      (∀ z ∈ comparisonHalfDisk, cuspU (Φ z) = 1 ↔ z = (t : ℂ) * I) ∧ cuspU (Φ ((t : ℂ) * I)) = 1 ∧
      ∃ d, HasDerivAt (fun z => cuspU (Φ z)) d ((t : ℂ) * I) ∧ d ≠ 0 := by
  have hp := central_point_mem_comparisonHalfDisk ht ht1
  refine ⟨fun z hz => cuspU_ne_zero (mem_ball_zero_iff.mp (hm hz)), ?_, ?_, ?_⟩
  · intro z hz
    rw [cuspU_eq_one_iff (mem_ball_zero_iff.mp (hm hz))]
    constructor
    · intro he
      exact hi hz hp (he.trans hc.symm)
    · rintro rfl
      exact hc
  · rw [hc, cuspU_zero]
  · have hΦ := (hd.differentiableAt (isOpen_comparisonHalfDisk.mem_nhds hp)).hasDerivAt
    have hΦne := TauCeti.deriv_ne_zero_of_injOn hd isOpen_comparisonHalfDisk hi hp
    refine ⟨16 * deriv Φ ((t : ℂ) * I), ?_, mul_ne_zero (by norm_num) hΦne⟩
    exact (hc.symm ▸ cuspU_hasDerivAt_zero).comp _ hΦ

end BelgianChocolate.CandidateUpperHalfDisk

/-! Reflection and cusp filling for a candidate first given on the upper half-disk.
The hypotheses are one-sided analytic and boundary data, not an assumed disk extension.
-/
namespace BelgianChocolate.CandidateReflection
open Complex Filter Metric Set Topology
open scoped ComplexConjugate

noncomputable def fillReflection (f : ℂ → ℂ) : ℂ → ℂ := Function.update (TauCeti.schwarzReflection f) 0 0

theorem fillReflection_zero (f : ℂ → ℂ) : fillReflection f 0 = 0 := by simp [fillReflection]

theorem fillReflection_upper {f : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im) : fillReflection f z = f z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  simp [fillReflection, hn, TauCeti.schwarzReflection_of_im_nonneg hz.le]

/-- A one-sided zero limit at the cusp suffices to fill the reflected function.
Continuity at zero on the real diameter is a conclusion, not an extra hypothesis. -/
theorem fillReflection_differentiableOn {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f ((ball 0 r \ {0}) ∩ {z : ℂ | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ z ∈ ball (0 : ℂ) r \ {0}, z.im = 0 → (f z).im = 0)
    (hlim : Tendsto f (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 0)) :
    DifferentiableOn ℂ (fillReflection f) (ball 0 r) := by
  let Ω : Set ℂ := ball 0 r \ {0}
  have ho : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have hs : MapsTo conj Ω Ω := by
    intro z hz
    exact ⟨by simpa only [mem_ball_zero_iff, norm_conj] using hz.1,
      by simpa only [mem_compl_iff, mem_singleton_iff, map_eq_zero] using hz.2⟩
  have hD : DifferentiableOn ℂ (TauCeti.schwarzReflection f) Ω :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric ho hs hc (hd.mono (fun _ h => ⟨h.1.1, h.2⟩)) hreal
  have hL : Tendsto (TauCeti.schwarzReflection f) (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (TauCeti.schwarzReflection_of_im_nonneg hz.le).symm
  have hL' := TauCeti.tendsto_nhdsNE_of_tendsto_nhdsWithin_im_pos hr hD
    (fun z hz => TauCeti.schwarzReflection_conj_of_real_on_axis hreal hz) hL
  have hF : ContinuousAt (fillReflection f) 0 := by
    rw [fillReflection, continuousAt_update_same]; exact hL'
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hr)).mp
  refine ⟨?_, hF⟩
  apply hD.congr
  intro z hz
  exact Function.update_of_ne hz.2 _ _

theorem fillReflection_conj {f : ℂ → ℂ} {r : ℝ} (hreal : ∀ z ∈ ball (0 : ℂ) r \ {0}, z.im = 0 → (f z).im = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    fillReflection f (conj z) = conj (fillReflection f z) := by
  by_cases hn : z = 0
  · simp [hn, fillReflection_zero]
  have hnc : conj z ≠ 0 := by simpa using hn
  simp only [fillReflection, Function.update_of_ne hn, Function.update_of_ne hnc]
  exact TauCeti.schwarzReflection_conj_of_real_on_axis hreal ⟨hz, hn⟩

theorem fillReflection_hasDerivAt_upper {f : ℂ → ℂ} {z d : ℂ} (hz : 0 < z.im) (hd : HasDerivAt f d z) :
    HasDerivAt (fillReflection f) d z := by
  apply hd.congr_of_eventuallyEq
  have he : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  filter_upwards [he] with w hw
  exact fillReflection_upper hw

theorem fillReflection_hasDerivAt_lower {f : ℂ → ℂ} {z d : ℂ} (hz : z.im < 0) (hd : HasDerivAt f d (conj z)) :
    HasDerivAt (fillReflection f) (conj d) z := by
  apply (TauCeti.hasDerivAt_schwarzReflection_of_im_neg hz hd).congr_of_eventuallyEq
  have he : ∀ᶠ w : ℂ in 𝓝 z, w.im < 0 := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz
  filter_upwards [he] with w hw
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  exact Function.update_of_ne hn _ _

open BelgianChocolate.SourceDiskPaths

/-- All puncture exclusions and the two simple one-points transport through
reflection. The only multiplicity not supplied from the open upper half-disk
is the zero at the cusp, stated separately as `hzero`. -/
theorem fillReflection_marked_of_simple_zero {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hdisk : DifferentiableOn ℂ (fillReflection f) (ball 0 1))
    (hreal : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z.im = 0 → (f z).im = 0)
    (havoid : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → z ≠ 0 → z ≠ (t : ℂ) * I → f z ∈ ({0,1}ᶜ : Set ℂ))
    (hplus : f ((t : ℂ) * I) = 1) (hplusSimple : ∃ d, HasDerivAt f d ((t : ℂ) * I) ∧ d ≠ 0)
    (hzero : ∃ d, HasDerivAt (fillReflection f) d 0 ∧ d ≠ 0) :
    MarkedCompetitor t (fillReflection f) ∧ RealSymmetricOnDisk (fillReflection f) := by
  have hp : 0 < ((t : ℂ) * I).im := by simpa using ht
  have hm : ((-(t : ℂ)) * I).im < 0 := by simpa using neg_neg_of_pos ht
  have hconj : conj ((-(t : ℂ)) * I) = (t : ℂ) * I := by simp
  have hn : ((-(t : ℂ)) * I) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')) I_ne_zero
  refine ⟨⟨hdisk, ?_, fillReflection_zero f, ?_, ?_, hzero, ?_, ?_⟩, fun z hz => fillReflection_conj hreal hz⟩
  · intro z hz
    have hzball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.1
    by_cases hi : 0 ≤ z.im
    · have he : fillReflection f z = f z := by
        simp [fillReflection, Function.update_of_ne hz.2.1, TauCeti.schwarzReflection_of_im_nonneg hi]
      rw [he]; exact havoid z hzball hi hz.2.1 hz.2.2.1
    · have hic : 0 ≤ (conj z).im := by simp only [conj_im]; linarith
      have hzc : conj z ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_conj] using hzball
      have hzc0 : conj z ≠ 0 := by simpa using hz.2.1
      have hzcp : conj z ≠ (t : ℂ) * I := by
        intro he
        apply hz.2.2.2
        have he' := congrArg conj he
        simpa using he'
      have ha := havoid (conj z) hzc hic hzc0 hzcp
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ha ⊢
      have he : fillReflection f z = conj (f (conj z)) := by
        simp [fillReflection, hz.2.1, TauCeti.schwarzReflection_of_im_neg (lt_of_not_ge hi)]
      rw [he]
      constructor
      · simpa using ha.1
      · intro hh
        apply ha.2
        have hh' := congrArg conj hh
        simpa using hh'
  · rw [fillReflection_upper hp, hplus]
  · simp only [fillReflection, Function.update_of_ne hn,
      TauCeti.schwarzReflection_of_im_neg hm, hconj, hplus, map_one]
  · obtain ⟨d, hd, hne⟩ := hplusSimple
    exact ⟨d, fillReflection_hasDerivAt_upper hp hd, hne⟩
  · obtain ⟨d, hd, hne⟩ := hplusSimple
    exact ⟨conj d, fillReflection_hasDerivAt_lower hm (hconj.symm ▸ hd), by simpa using hne⟩

end BelgianChocolate.CandidateReflection

/-! The angular multiplicity argument at the real source cusp. -/

namespace BelgianChocolate.SourceDiskPaths

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

set_option maxHeartbeats 800000

private theorem real_mul_im (x : ℝ) (w : ℂ) : ((x : ℂ)*w).im = x*w.im := by simp [Complex.mul_im]

private theorem ray_limit (w : ℂ) : Tendsto (fun x : ℝ => (x : ℂ)*w) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have h : Continuous (fun x : ℝ => (x : ℂ)*w) := by fun_prop
  simpa only [ofReal_zero, zero_mul] using
    (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

private theorem leading_real {f g : ℂ → ℂ} {n : ℕ} (hg : ContinuousAt g 0)
    (hreal : ∀ᶠ z in 𝓝 (0 : ℂ), f (conj z) = conj (f z))
    (hfg : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z^n*g z) : (g 0).im = 0 := by
  have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by simpa using ray_limit 1
  have hlim := (continuous_im.continuousAt.comp hg).tendsto.comp hr
  apply tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
  filter_upwards [hr.eventually hfg, hr.eventually hreal,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx hconj hpos
  have he := congrArg Complex.im hconj
  simp only [conj_ofReal, conj_im, hx, ← ofReal_pow, real_mul_im] at he
  change (g (x : ℂ)).im = 0
  have hxp : 0 < x^n := pow_pos hpos n
  exact (mul_eq_zero.mp (show x^n*(g (x : ℂ)).im = 0 by linarith)).resolve_left hxp.ne'

private theorem leading_upper {f g : ℂ → ℂ} {n : ℕ} (hg : ContinuousAt g 0)
    (hfg : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z^n*g z) (hsign : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (f z).im)
    {w : ℂ} (hw : 0 < w.im) : 0 ≤ (w^n*g 0).im := by
  have hlim := (continuous_im.continuousAt.comp (hg.const_mul (w^n))).tendsto.comp (ray_limit w)
  apply ge_of_tendsto hlim
  filter_upwards [(ray_limit w).eventually hfg, (ray_limit w).eventually hsign,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx hsign hxpos
  have hp : 0 < ((x : ℂ)*w).im := by rw [real_mul_im]; exact mul_pos hxpos hw
  have h := hsign hp
  rw [hx, mul_pow, ← ofReal_pow, mul_assoc, real_mul_im] at h
  exact (pos_of_mul_pos_right h (pow_pos hxpos n).le).le

private theorem leading_sin {f g : ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hg : ContinuousAt g 0)
    (hfg : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z^n*g z) (hsign : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (f z).im)
    (hreal : (g 0).im = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < n*Real.pi) :
    0 ≤ Real.sin θ*(g 0).re := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let w := Complex.exp (((θ / n : ℝ) : ℂ)*I)
  have hw : 0 < w.im := by
    simp only [w, exp_im, mul_I_re, ofReal_im, neg_zero, Real.exp_zero, mul_I_im, ofReal_re, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos hθ hn') ((div_lt_iff₀ hn').mpr (by linarith))
  have hpow : w^n = Complex.exp ((θ : ℂ)*I) := by
    change (Complex.exp (((θ / n : ℝ) : ℂ)*I))^n = _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
  have hh := leading_upper (w := w) (n := n) hg hfg hsign hw
  rw [hpow, mul_im, hreal, mul_zero, zero_add] at hh
  simpa only [exp_im, mul_I_re, ofReal_im, neg_zero, Real.exp_zero, mul_I_im, ofReal_re, one_mul] using hh

/-- A holomorphic real-symmetric germ vanishing at the origin has a strictly
positive real derivative if its imaginary part is positive throughout the
nearby open upper half-plane. -/
theorem positive_derivative_of_upper_sign_germ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hreal : ∀ᶠ z in 𝓝 (0 : ℂ), f (conj z) = conj (f z)) (hsign : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (f z).im) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt f (d : ℂ) 0 := by
  have hnon : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro hz
    obtain ⟨x, hx, hh, hp⟩ := (((ray_limit I).eventually hz).and
      (((ray_limit I).eventually hsign).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
    have h := hh (by simpa using hp)
    simp [hx] at h
  obtain ⟨n, g, hg, hgn, heq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnon
  have hfg : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z^n*g z := by simpa using heq
  have hn : 0 < n := by
    by_contra! he
    have en : n = 0 := by omega
    have he₀ := mem_of_mem_nhds hfg
    change f 0 = _ at he₀; simp [en, h0, hgn.symm] at he₀
  have hi := leading_real hg.continuousAt hreal hfg
  have hh {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < n*Real.pi) := leading_sin hn hg.continuousAt hfg hsign hi hθ hθ'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have hpos : 0 ≤ (g 0).re := by simpa using hh (θ := Real.pi/2) (by linarith) (by nlinarith)
  have hp : 0 < (g 0).re := by
    refine lt_of_le_of_ne hpos ?_
    intro e
    exact hgn (Complex.ext (by simpa using e.symm) (by simpa using hi))
  have hn₁ : n = 1 := by
    by_contra h
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hsin := hh (θ := Real.pi+Real.pi/2) (by linarith) (by nlinarith)
    simp only [Real.sin_add, Real.sin_pi, zero_mul, Real.cos_pi, Real.sin_pi_div_two,
      mul_one, zero_add, neg_one_mul] at hsin
    linarith
  have hder : HasDerivAt (fun z : ℂ => z*g z) (g 0) 0 := by
    simpa [Pi.mul_def] using (hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
  have he : f =ᶠ[𝓝 (0 : ℂ)] (fun z => z*g z) := by
    filter_upwards [hfg] with z hz using (by simpa [hn₁] using hz)
  have hr : ((g 0).re : ℂ) = g 0 := Complex.ext (by simp) (by simp [hi])
  exact ⟨_, hp, hr.symm ▸ hder.congr_of_eventuallyEq he⟩

theorem positive_derivative_of_upper_sign {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hreal : RealSymmetricOnDisk f)
    (hsign : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (f z).im) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt f (d : ℂ) 0 := by
  apply positive_derivative_of_upper_sign_germ hf h0 _ hsign
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz using hreal z hz

end BelgianChocolate.SourceDiskPaths

/-! One-sided analytic candidate data imply a real-symmetric marked disk
competitor. In particular neither a disk extension nor zero simplicity is
assumed: both are conclusions of reflection, removability and the cusp sign.
-/
namespace BelgianChocolate.CandidateReflection
open Complex Filter Metric Set Topology BelgianChocolate.SourceDiskPaths

theorem fillReflection_marked_of_upper_data {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn f ((ball 0 1 \ {0}) ∩ {z : ℂ | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball 0 1 ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z.im = 0 → (f z).im = 0)
    (havoid : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → z ≠ 0 → z ≠ (t : ℂ) * I → f z ∈ ({0,1}ᶜ : Set ℂ))
    (hplus : f ((t : ℂ) * I) = 1) (hplusSimple : ∃ d, HasDerivAt f d ((t : ℂ) * I) ∧ d ≠ 0)
    (hlim : Tendsto f (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 0))
    (hsign : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] 0, 0 < (f z).im) :
    MarkedCompetitor t (fillReflection f) ∧ RealSymmetricOnDisk (fillReflection f) ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt (fillReflection f) (d : ℂ) 0) ∧
      EqOn (fillReflection f) f (ball 0 1 ∩ {z : ℂ | 0 < z.im}) := by
  have hD := fillReflection_differentiableOn zero_lt_one hc hd hreal hlim
  have hR : RealSymmetricOnDisk (fillReflection f) := fun _ hz => fillReflection_conj hreal hz
  have hS : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (fillReflection f z).im := by
    filter_upwards [eventually_nhdsWithin_iff.mp hsign] with z hz hi
    rw [fillReflection_upper hi]; exact hz hi
  obtain ⟨d, hpos, hder⟩ := positive_derivative_of_upper_sign
    (hD.analyticAt (ball_mem_nhds 0 zero_lt_one)) (fillReflection_zero f) hR hS
  have hM := fillReflection_marked_of_simple_zero ht hD hreal havoid hplus hplusSimple
    ⟨(d : ℂ), hder, Complex.ofReal_ne_zero.mpr hpos.ne'⟩
  exact ⟨hM.1, hM.2, ⟨d, hpos, hder⟩, fun _ hz => fillReflection_upper hz.2⟩

end BelgianChocolate.CandidateReflection

namespace BelgianChocolate.CandidateReflection
open Complex Filter Metric Set Topology BelgianChocolate.HarmonicComparison BelgianChocolate.ModularLambdaRatio
open BelgianChocolate.MarkedRealAxis BelgianChocolate.CandidateModularBoundary
open BelgianChocolate.SourceDiskPaths BelgianChocolate.CandidateUpperHalfDisk

theorem norm_lt_one_of_curvedEdge {w : ℂ} (hw : w ∈ curvedEdge) : ‖w‖ < 1 := by
  obtain ⟨θ, hθ, rfl⟩ := hw
  have ha : 0 < Real.sqrt (θ * (Real.pi - θ)) := Real.sqrt_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im,
    zero_sub, neg_zero, Real.exp_zero, mul_one]
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)

theorem cuspU_comp_diameter_data {Φ : ℂ → ℂ} (hn : ∀ x ∈ Ioo (-1 : ℝ) 0, Φ (x : ℂ) ∈ curvedEdge)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (-1 : ℝ) 0, Φ (x : ℂ) = (y : ℂ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) (him : z.im = 0) :
    ‖Φ z‖ < 1 ∧ (cuspU (Φ z)).im = 0 ∧ cuspU (Φ z) ∈ ({0,1}ᶜ : Set ℂ) := by
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
  have hr : |z.re| < 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he]; exact mem_ball_zero_iff.mp hz.1
  have hr0 : z.re ≠ 0 := by
    intro h
    apply hz.2
    rw [← he, h, ofReal_zero]; exact mem_singleton 0
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · have hΦ : Φ z ∈ curvedEdge := he ▸ hn z.re ⟨(abs_lt.mp hr).1, hneg⟩
    obtain ⟨hi, hs⟩ := cuspU_curvedEdge_negative hΦ
    refine ⟨norm_lt_one_of_curvedEdge hΦ, hi, ?_⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro h <;> rw [h] at hs <;> norm_num at hs
  · obtain ⟨y, hy, hΦ⟩ := hp z.re ⟨hpos, (abs_lt.mp hr).2⟩
    rw [he] at hΦ
    rw [hΦ]
    refine ⟨?_, cuspU_real_interval hy⟩
    rw [norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨hy.1, by linarith [hy.2]⟩

/-- The actual normalized univalent chart and its two marked real edges
supply all interior and ordinary-boundary candidate data. Only the cusp
limit and the cusp upper-side sign remain geometric inputs. -/
theorem marked_of_normalized_chart {t : ℝ} {Φ : ℂ → ℂ} (ht : 0 < t) (ht1 : t < 1)
    (hd : DifferentiableOn ℂ Φ comparisonHalfDisk) (hm : MapsTo Φ comparisonHalfDisk (ball 0 1))
    (hi : InjOn Φ comparisonHalfDisk) (hz : Φ ((t : ℂ) * I) = 0)
    (hc : ContinuousOn Φ ((ball 0 1 \ {0}) ∩ {z : ℂ | 0 ≤ z.im}))
    (hn : ∀ x ∈ Ioo (-1 : ℝ) 0, Φ (x : ℂ) ∈ curvedEdge)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (-1 : ℝ) 0, Φ (x : ℂ) = (y : ℂ))
    (hlim : Tendsto (fun z => cuspU (Φ z)) (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 0))
    (hsign : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] 0, 0 < (cuspU (Φ z)).im) :
    MarkedCompetitor t (fillReflection (fun z => cuspU (Φ z))) ∧
      RealSymmetricOnDisk (fillReflection (fun z => cuspU (Φ z))) ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt (fillReflection (fun z => cuspU (Φ z))) (d : ℂ) 0) ∧
      EqOn (fillReflection (fun z => cuspU (Φ z))) (fun z => cuspU (Φ z)) comparisonHalfDisk := by
  have hboundary := fun z hz him => cuspU_comp_diameter_data hn hp (z := z) hz him
  have hfullmaps : MapsTo Φ ((ball 0 1 \ {0}) ∩ {z : ℂ | 0 ≤ z.im}) {w : ℂ | ‖w‖ < 1} := by
    intro z hz
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with hzero | hpos
    · exact (hboundary z hz.1 hzero.symm).1
    · exact mem_ball_zero_iff.mp (hm ⟨hz.1.1, hpos⟩)
  have hcont : ContinuousOn (fun z => cuspU (Φ z)) ((ball 0 1 \ {0}) ∩ {z : ℂ | 0 ≤ z.im}) :=
    cuspU_differentiableOn.continuousOn.comp hc hfullmaps
  obtain ⟨hnozero, hone, honeval, hsimple⟩ := cuspU_comp_upper_markings ht ht1 hd hm hi hz
  apply fillReflection_marked_of_upper_data ht hcont (cuspU_comp_differentiableOn hd hm)
    (fun z hz him => (hboundary z hz him).2.1) _ honeval hsimple hlim hsign
  intro z hz hzim hnz hnplus
  rcases hzim.eq_or_lt with heq | hpos
  · exact (hboundary z ⟨hz, hnz⟩ heq.symm).2.2
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hnozero z ⟨hz, hpos⟩, fun h => hnplus ((hone z ⟨hz, hpos⟩).mp h)⟩

end BelgianChocolate.CandidateReflection
