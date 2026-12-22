import Goldberg.Chocolate.CandidateFromChart
import Goldberg.Chocolate.MarkedCompetitorComparison
import Goldberg.Chocolate.BalancedParameters
import Goldberg.Chocolate.UnfoldedSlitNormalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import Goldberg.Chocolate.SlitHarmonicMeasure

/-! Realization of the comparison candidate by reflection of its actual
modular projection. The remaining inputs are normalized slit-chart data.
-/
namespace BelgianChocolate.CandidateReflection
open Complex Filter Metric Set Topology BelgianChocolate.HarmonicComparison BelgianChocolate.ModularLambdaRatio
open BelgianChocolate.SlitBoundaryGeometry BelgianChocolate.SlitSquareRoot BelgianChocolate.SourceDiskPaths

theorem marked_of_unfolded_slit_chart {t α : ℝ} {Φ : ℂ → ℂ} (ht : 0 < t) (ht1 : t < 1) (hα : -1 < α)
    (hd : DifferentiableOn ℂ Φ comparisonHalfDisk) (hm : MapsTo Φ comparisonHalfDisk (candidateSlit α))
    (hi : InjOn Φ comparisonHalfDisk) (hz : Φ ((t : ℂ) * I) = 0)
    (hc : ContinuousOn Φ ((ball 0 1 \ {0}) ∩ {z : ℂ | 0 ≤ z.im}))
    (hn : ∀ x ∈ Ioo (-1 : ℝ) 0, Φ (x : ℂ) ∈ BelgianChocolate.MarkedRealAxis.curvedEdge)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (-1 : ℝ) 0, Φ (x : ℂ) = (y : ℂ))
    (hP : Tendsto (fun z => unfolding α (Φ z)) (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 ((Real.sqrt (1+α) : ℂ) * I))) :
    MarkedCompetitor t (fillReflection (fun z => cuspU (Φ z))) ∧
      RealSymmetricOnDisk (fillReflection (fun z => cuspU (Φ z))) ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt (fillReflection (fun z => cuspU (Φ z))) (d : ℂ) 0) ∧
      EqOn (fillReflection (fun z => cuspU (Φ z))) (fun z => cuspU (Φ z)) comparisonHalfDisk := by
  have hmem : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ), Φ z ∈ candidateSlit α := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one),
      self_mem_nhdsWithin] with z hz him
    exact hm ⟨hz, him⟩
  obtain ⟨hlim, hsign⟩ := cuspU_of_unfolded_upper_endpoint hα hmem hP
  exact marked_of_normalized_chart ht ht1 hd
    (fun z hz => radialDomain_subset_ball (hm hz).1) hi hz hc hn hp hlim hsign

/-- The analytic realization is now a conclusion of the geometric comparison
candidate, its univalence, slit range and marked prime-end approach. -/
theorem exists_marked_realization_of_comparisonCandidate {t α : ℝ} {Φ : ℂ → ℂ}
    (ht : 0 < t) (ht1 : t < 1) (hα : -1 < α) (hΦ : ComparisonCandidate t Φ) (hi : InjOn Φ comparisonHalfDisk)
    (hm : MapsTo Φ comparisonHalfDisk (candidateSlit α))
    (hP : Tendsto (fun z => unfolding α (Φ z)) (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 ((Real.sqrt (1+α) : ℂ) * I))) :
    ∃ fs : ℂ → ℂ, MarkedCompetitor t fs ∧ RealSymmetricOnDisk fs ∧
      (∀ z ∈ comparisonHalfDisk, cuspU (Φ z) = fs z) ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt fs (d : ℂ) 0 := by
  have hc : ContinuousOn Φ ((ball 0 1 \ {0}) ∩ {z : ℂ | 0 ≤ z.im}) := by
    apply hΦ.continuous.mono
    intro z hz
    rw [closure_comparisonHalfDisk]; exact ⟨(mem_ball_zero_iff.mp hz.1.1).le, hz.2⟩
  obtain ⟨hM, hR, hD, hEq⟩ := marked_of_unfolded_slit_chart ht ht1 hα hΦ.differentiable
    hm hi hΦ.center hc hΦ.negative hΦ.positive hP
  exact ⟨_, hM, hR, fun z hz => (hEq hz).symm, hD⟩

end BelgianChocolate.CandidateReflection

/-! Images of the marked boundary arcs in the Joukowski coordinate. -/

namespace BelgianChocolate.NormalizationCenter

open Complex Metric Set UpperHalfDisk

/-- Negative part of the source diameter, excluding its two endpoints. -/
def negDiameter : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Ioo (-1 : ℝ) 0

/-- Positive part of the source diameter, excluding its two endpoints. -/
def posDiameter : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Ioo (0 : ℝ) 1

/-- Upper circular part of the source frontier, excluding its two endpoints. -/
def outerArc : Set ℂ := {z | ‖z‖ = 1 ∧ 0 < z.im}

theorem joukowski_ofReal (x : ℝ) : joukowski (x : ℂ) = ((x + x⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

theorem joukowski_neg (z : ℂ) : joukowski (-z) = -joukowski z := by simp [joukowski, add_comm]

@[simp] theorem joukowski_one : joukowski 1 = 2 := by norm_num [joukowski]

@[simp] theorem joukowski_neg_one : joukowski (-1) = -2 := by rw [joukowski_neg, joukowski_one]

private theorem exists_real_preimage {w : ℝ} (hw : 2 < w) : ∃ x ∈ Ioo (0 : ℝ) 1, x + x⁻¹ = w := by
  let d := Real.sqrt (w ^ 2 - 4)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = w ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hp : 2 < w + d := by linarith
  have hp0 : 0 < w + d := by linarith
  refine ⟨2 / (w + d), ⟨by positivity, (div_lt_iff₀ hp0).2 (by simpa using hp)⟩, ?_⟩
  field_simp [hp0.ne']
  linear_combination hd2

private theorem two_lt_real_joukowski {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : 2 < x + x⁻¹ := by
  rw [inv_eq_one_div]
  have he : x + 1 / x = (x * x + 1) / x := by field_simp
  rw [he, lt_div_iff₀ h.1]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.ne)]

theorem image_joukowski_posDiameter : joukowski '' posDiameter = (Complex.ofReal : ℝ → ℂ) '' Ioi (2 : ℝ) := by
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + x⁻¹, two_lt_real_joukowski hx, (joukowski_ofReal x).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, he⟩ := exists_real_preimage hw
    refine ⟨(x : ℂ), ⟨x, hx, rfl⟩, ?_⟩
    rw [joukowski_ofReal, he]

theorem image_joukowski_negDiameter : joukowski '' negDiameter = (Complex.ofReal : ℝ → ℂ) '' Iio (-2 : ℝ) := by
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := two_lt_real_joukowski hx'
    rw [inv_neg] at h
    exact ⟨x + x⁻¹, by change x + x⁻¹ < -2; linarith, (joukowski_ofReal x).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : 2 < -w := by linarith [show w < -2 from hw]
    obtain ⟨x, hx, he⟩ := exists_real_preimage hw'
    refine ⟨((-x : ℝ) : ℂ), ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩, ?_⟩
    rw [joukowski_ofReal, inv_neg, ← neg_add, he, neg_neg]

theorem image_joukowski_outerArc : joukowski '' outerArc = (Complex.ofReal : ℝ → ℂ) '' Ioo (-2 : ℝ) 2 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have he : ‖z‖ = 1 := hz.1
    have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, he, pow_two] using normSq_eq_norm_sq z
    have him : 0 < z.im := hz.2
    have hre : -1 < z.re ∧ z.re < 1 := by constructor <;> nlinarith [sq_pos_of_pos him]
    refine ⟨2 * z.re, ⟨by linarith [hre.1], by linarith [hre.2]⟩, Complex.ext ?_ ?_⟩
    · rw [ofReal_re, joukowski_re, he]
      norm_num; ring
    · rw [ofReal_im, joukowski_im, he]
      norm_num
  · rintro ⟨w, hw, rfl⟩
    let x : ℝ := w/2
    let y : ℝ := Real.sqrt (1 - x ^ 2)
    let z : ℂ := ⟨x,y⟩
    have hx : x ^ 2 < 1 := by
      have ha : -1 < x := by dsimp [x]; linarith [hw.1]
      have hb : x < 1 := by dsimp [x]; linarith [hw.2]
      nlinarith [mul_pos (sub_pos.mpr hb) (by linarith : 0 < 1 + x)]
    have hy : 0 < y := Real.sqrt_pos.2 (sub_pos.mpr hx)
    have hy2 : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx.le)
    have hnorm : ‖z‖ = 1 := by
      have hh := normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at hh
      change x * x + y * y = _ at hh; nlinarith [norm_nonneg z]
    refine ⟨z, ⟨hnorm, hy⟩, Complex.ext ?_ ?_⟩
    · rw [joukowski_re, hnorm, ofReal_re]
      change x * (1 + ((1 : ℝ) ^ 2)⁻¹) = w
      dsimp [x]; norm_num
    · rw [joukowski_im, hnorm, ofReal_im]
      norm_num

end BelgianChocolate.NormalizationCenter

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Filter Metric Set Topology
open BelgianChocolate.NormalizationCenter BelgianChocolate.HarmonicComparison BelgianChocolate.SlitSquareRoot

theorem negJ_bij : BijOn (fun z => -joukowski z) comparisonHalfDisk UpperHalfPlane.upperHalfPlaneSet := by
  have he : comparisonHalfDisk = BelgianChocolate.UpperHalfDisk.domain := comparisonHalfDisk_eq_norm
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change 0 < (-joukowski z).im
    rw [neg_im, neg_pos]; exact joukowski_mapsTo hz
  · intro z hz w hw h
    exact joukowski_injOn hz hw (neg_injective h)
  · intro w hw
    have hn : -w ∈ lowerHalfPlane := by
      change (-w).im < 0
      rw [neg_im]; exact neg_neg_of_pos hw
    obtain ⟨z, hz, he⟩ := joukowski_surjOn hn
    exact ⟨z, hz, by change -joukowski z = w; rw [he, neg_neg]⟩

theorem negJ_holo : DifferentiableOn ℂ (fun z => -joukowski z) comparisonHalfDisk := by
  rw [comparisonHalfDisk_eq_norm]; exact differentiableOn_joukowski.neg

noncomputable def rawPhysicalChart (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := folding α (F (-joukowski z))

theorem rawPhysicalChart_bij {α : ℝ} {F : ℂ → ℂ} (hF : UnfoldedHalfPlaneChart α F) :
    BijOn (rawPhysicalChart α F) comparisonHalfDisk (candidateSlit α) :=
  (folding_bijOn_unfoldedDomain α).comp (hF.interior_bij.comp negJ_bij)

theorem rawPhysicalChart_holo {α : ℝ} {F : ℂ → ℂ} (hF : UnfoldedHalfPlaneChart α F) :
    DifferentiableOn ℂ (rawPhysicalChart α F) comparisonHalfDisk :=
  (differentiable_folding α).comp_differentiableOn (hF.holo.comp negJ_holo negJ_bij.mapsTo)

theorem rawPhysicalChart_negative {α : ℝ} {F : ℂ → ℂ}
    (hside : ∀ x : ℝ, 2 < x → folding α (F (x : ℂ)) ∈ MarkedRealAxis.curvedEdge)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    rawPhysicalChart α F (x : ℂ) ∈ MarkedRealAxis.curvedEdge := by
  have hj : joukowski (x : ℂ) ∈ Complex.ofReal '' Iio (-2 : ℝ) := by
    rw [← image_joukowski_negDiameter]; exact mem_image_of_mem _ ⟨x, hx, rfl⟩
  obtain ⟨y,hy,he⟩ := hj
  unfold rawPhysicalChart
  rw [← he, ← ofReal_neg]
  exact hside (-y) (by change y < -2 at hy; linarith)

theorem rawPhysicalChart_positive {α : ℝ} {F : ℂ → ℂ}
    (hside : ∀ x : ℝ, x < -2 → ∃ y ∈ Ioo (-1 : ℝ) 0, folding α (F (x : ℂ)) = (y : ℂ))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ y ∈ Ioo (-1 : ℝ) 0, rawPhysicalChart α F (x : ℂ) = (y : ℂ) := by
  have hj : joukowski (x : ℂ) ∈ Complex.ofReal '' Ioi (2 : ℝ) := by
    rw [← image_joukowski_posDiameter]; exact mem_image_of_mem _ ⟨x, hx, rfl⟩
  obtain ⟨y,hy,he⟩ := hj
  unfold rawPhysicalChart
  rw [← he, ← ofReal_neg]
  exact hside (-y) (by change 2 < y at hy; linarith)

theorem rawPhysicalChart_outer {α : ℝ} {F : ℂ → ℂ} (hside : ∀ x ∈ Ioo (-2 : ℝ) 2,
      ‖folding α (F (x : ℂ))‖ = 1 ∧ (folding α (F (x : ℂ))).im < 0) :
    MapsTo (rawPhysicalChart α F) comparisonOuterArc {p | ‖p‖ = 1 ∧ p.im < 0} := by
  intro z hz
  have hj : joukowski z ∈ Complex.ofReal '' Ioo (-2 : ℝ) 2 := by
    rw [← image_joukowski_outerArc]; exact mem_image_of_mem _ hz
  obtain ⟨y,hy,he⟩ := hj
  change ‖folding α (F (-joukowski z))‖ = 1 ∧ (folding α (F (-joukowski z))).im < 0
  rw [← he, ← ofReal_neg]; exact hside (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

end BelgianChocolate.SlitBoundaryGeometry

/-! Continuous extension of the three-point-normalized unfolded chart at
the pole of the half-disc Joukowski coordinate. -/
namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Filter Metric Topology Bornology BelgianChocolate.HarmonicComparison
open BelgianChocolate.NormalizationCenter BelgianChocolate.SlitSquareRoot

noncomputable def diskUnfoldedExtension (α : ℝ) (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun z ↦ F (-joukowski z)) 0 (upperBankEnd α)

@[simp] theorem diskUnfoldedExtension_zero (α : ℝ) (F : ℂ → ℂ) :
    diskUnfoldedExtension α F 0 = upperBankEnd α := by simp [diskUnfoldedExtension]

theorem diskUnfoldedExtension_of_ne_zero (α : ℝ) (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    diskUnfoldedExtension α F z = F (-joukowski z) := by simp [diskUnfoldedExtension,hz]

theorem tendsto_neg_joukowski_pole : Tendsto (fun z : ℂ ↦ -joukowski z) (𝓝[≠] 0) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  have hinv : Tendsto (fun z : ℂ ↦ ‖z⁻¹‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 :=
    Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one))
      (fun _ hz ↦ mem_ball_zero_iff.mp hz)
  refine tendsto_atTop.mpr fun A ↦ ?_
  filter_upwards [hsmall,hinv.eventually (eventually_ge_atTop (A+1))] with z hz hz'
  have htri := norm_sub_le (z + z⁻¹) z
  rw [add_sub_cancel_left] at htri; simp only [norm_neg,joukowski]
  linarith

private theorem neg_joukowski_closed_maps :
    MapsTo (fun z : ℂ ↦ -joukowski z) (closure comparisonHalfDisk \ {0}) {w : ℂ | 0 ≤ w.im} := by
  rintro z ⟨hz,hne⟩
  rw [closure_comparisonHalfDisk] at hz
  change z ≠ 0 at hne
  have hpos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) _
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [hz.1, norm_nonneg z]
  have hinv : 1 ≤ (‖z‖ ^ 2)⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hpos,one_mul]; exact hsq
  change 0 ≤ (-joukowski z).im
  rw [Complex.neg_im, neg_nonneg,joukowski_im]
  exact mul_nonpos_of_nonneg_of_nonpos hz.2 (sub_nonpos.mpr hinv)

theorem UnfoldedHalfPlaneChart.continuousOn_diskUnfoldedExtension {α : ℝ} {F : ℂ → ℂ}
    (h : UnfoldedHalfPlaneChart α F) : ContinuousOn (diskUnfoldedExtension α F) (closure comparisonHalfDisk) := by
  rw [diskUnfoldedExtension,continuousOn_update_iff]
  constructor
  · apply h.cont.comp _ neg_joukowski_closed_maps
    exact fun z hz ↦ (hasDerivAt_joukowski (show z ≠ 0 from hz.2)).continuousAt.neg.continuousWithinAt
  · intro _
    apply h.at_infty.comp
    refine tendsto_inf.mpr ⟨tendsto_neg_joukowski_pole.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.2), ?_⟩
    exact tendsto_principal.mpr (Filter.mem_of_superset self_mem_nhdsWithin neg_joukowski_closed_maps)

private theorem upper_eventually_halfDisk : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] 0, z ∈ comparisonHalfDisk := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz hb
  exact ⟨hb,hz⟩

theorem UnfoldedHalfPlaneChart.unfolding_folded_extension_at_zero {α : ℝ} {F : ℂ → ℂ}
    (h : UnfoldedHalfPlaneChart α F) :
    Tendsto (fun z ↦ unfolding α (folding α (diskUnfoldedExtension α F z)))
      (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 (upperBankEnd α)) := by
  have hzero : (0 : ℂ) ∈ closure comparisonHalfDisk := by rw [closure_comparisonHalfDisk]; simp
  have hId : Tendsto id (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝[closure comparisonHalfDisk] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      upper_eventually_halfDisk.mono fun _ hz ↦ subset_closure hz⟩
  have hlim := (h.continuousOn_diskUnfoldedExtension 0 hzero).tendsto.comp hId
  rw [diskUnfoldedExtension_zero] at hlim
  apply hlim.congr'
  filter_upwards [upper_eventually_halfDisk] with z hz
  have hnorm : z ∈ UpperHalfDisk.domain := by
    rw [comparisonHalfDisk_eq_norm] at hz; exact hz
  have hne : z ≠ 0 := by rintro rfl; exact (lt_irrefl 0) hnorm.2
  have him : 0 < (-joukowski z).im := by
    rw [Complex.neg_im,neg_pos]; exact joukowski_mapsTo hnorm
  change diskUnfoldedExtension α F z = unfolding α (folding α (diskUnfoldedExtension α F z))
  rw [diskUnfoldedExtension_of_ne_zero _ _ hne, unfolding_folding_of_re_pos (h.interior_bij.mapsTo him).1]

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Filter Metric Set Topology
open BelgianChocolate.NormalizationCenter BelgianChocolate.HarmonicComparison BelgianChocolate.SlitSquareRoot

noncomputable def physicalDiskChart (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := folding α (diskUnfoldedExtension α F z)

theorem physicalDiskChart_of_ne_zero {α : ℝ} {F : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    physicalDiskChart α F z = rawPhysicalChart α F z := by
  rw [physicalDiskChart, diskUnfoldedExtension_of_ne_zero _ _ hz]; rfl

private theorem halfDisk_ne_zero {z : ℂ} (hz : z ∈ comparisonHalfDisk) : z ≠ 0 := by
  rintro rfl
  exact (lt_irrefl (0 : ℝ)) (by simpa only [Set.mem_ofPred_eq, Complex.zero_im] using hz.2)

theorem physicalDiskChart_bij {α : ℝ} {F : ℂ → ℂ} (hF : UnfoldedHalfPlaneChart α F) :
    BijOn (physicalDiskChart α F) comparisonHalfDisk (candidateSlit α) :=
  (rawPhysicalChart_bij hF).congr (fun _ hz => (physicalDiskChart_of_ne_zero (halfDisk_ne_zero hz)).symm)

theorem physicalDiskChart_holo {α : ℝ} {F : ℂ → ℂ} (hF : UnfoldedHalfPlaneChart α F) :
    DifferentiableOn ℂ (physicalDiskChart α F) comparisonHalfDisk :=
  (rawPhysicalChart_holo hF).congr (fun _ hz => physicalDiskChart_of_ne_zero (halfDisk_ne_zero hz))

theorem physicalDiskChart_continuous {α : ℝ} {F : ℂ → ℂ} (hF : UnfoldedHalfPlaneChart α F) :
    ContinuousOn (physicalDiskChart α F) (closure comparisonHalfDisk) :=
  (differentiable_folding α).continuous.comp_continuousOn hF.continuousOn_diskUnfoldedExtension

/-- The three-point-normalized target chart, composed with `-J`, gives every
comparison boundary condition. The sole remaining normalization is its center. -/
theorem physicalDiskChart_comparisonCandidate {t α : ℝ} {F : ℂ → ℂ}
    (hl : -1 < α) (hr : α < 0) (hF : UnfoldedHalfPlaneChart α F) (hR : F 2 = rightEnd α)
    (hbank : ∀ x : ℝ, x < -2 → ∃ y ∈ Ioo (-1 : ℝ) 0, folding α (F (x : ℂ)) = (y : ℂ))
    (hlower : ∀ x ∈ Ioo (-2 : ℝ) 2, ‖folding α (F (x : ℂ))‖ = 1 ∧ (folding α (F (x : ℂ))).im < 0)
    (hupper : ∀ x : ℝ, 2 < x → folding α (F (x : ℂ)) ∈ MarkedRealAxis.curvedEdge)
    (hcenter : physicalDiskChart α F ((t : ℂ) * I) = 0) :
    ComparisonCandidate t (physicalDiskChart α F) where
  differentiable := physicalDiskChart_holo hF
  maps := fun z hz => radialDomain_subset_ball ((physicalDiskChart_bij hF).mapsTo hz).1
  center := hcenter
  continuous := physicalDiskChart_continuous hF
  negative := by
    intro x hx
    rw [physicalDiskChart_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.2.ne)]
    exact rawPhysicalChart_negative hupper hx
  positive := by
    intro x hx
    rw [physicalDiskChart_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne')]
    exact rawPhysicalChart_positive hbank hx
  outer := by
    intro z hz
    have hn : z ≠ 0 := by
      intro h
      have hv := hz.1
      rw [h, norm_zero] at hv; norm_num at hv
    rw [physicalDiskChart_of_ne_zero hn]; exact rawPhysicalChart_outer hlower hz
  endValues := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · left
      rw [physicalDiskChart_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), rawPhysicalChart,
        joukowski_neg_one, neg_neg, hR, folding_rightEnd hl hr]
    · right
      rw [physicalDiskChart, diskUnfoldedExtension_zero, folding_upperBankEnd hl hr]

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.NormalizationCenter
open Complex Set

/-- Ordered angle of the boundary point on the circle corresponding to a
real prevertex under the inverse Cayley transform. -/
noncomputable def cayleyAngle (x : ℝ) := Real.pi + 2 * Real.arctan x

theorem cayleyAngle_mem (x : ℝ) : cayleyAngle x ∈ Ioo 0 (2*Real.pi) := by
  constructor <;> dsimp [cayleyAngle] <;> linarith [Real.arctan_lt_pi_div_two x,Real.neg_pi_div_two_lt_arctan x]

theorem cayleyAngle_strictMono : StrictMono cayleyAngle := by
  intro x y h
  dsimp [cayleyAngle]; linarith [Real.arctan_strictMono h]

theorem cayleyAngle_surjOn : SurjOn cayleyAngle univ (Ioo 0 (2*Real.pi)) := by
  intro θ hθ
  refine ⟨Real.tan ((θ-Real.pi)/2),mem_univ _,?_⟩
  unfold cayleyAngle
  rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]; ring

theorem cayley_circle_at_angle (x : ℝ) :
    I*(1+circleMap 0 1 (cayleyAngle x))/(1-circleMap 0 1 (cayleyAngle x)) = (x : ℂ) := by
  let a := Real.arctan x
  let u : ℂ := exp ((a : ℂ)*I)
  have hu : u ≠ 0 := exp_ne_zero _
  have hs : Real.sin a = x * Real.cos a := by
    have h := Real.tan_arctan x
    rw [Real.tan_eq_sin_div_cos] at h
    exact (div_eq_iff (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩).ne').mp h
  have hu1 : u = (Real.cos a : ℂ) + (Real.sin a : ℂ)*I := by simpa [u] using exp_mul_I (a : ℂ)
  have hu2 : u⁻¹ = (Real.cos a : ℂ) - (Real.sin a : ℂ)*I := by
    rw [show u⁻¹ = exp (((-a : ℝ) : ℂ)*I) by simp [u,exp_neg]]
    simpa [sub_eq_add_neg] using exp_mul_I ((-a : ℝ) : ℂ)
  have hθ : circleMap 0 1 (cayleyAngle x) = -u^2 := by
    simp only [cayleyAngle,circleMap_zero,Complex.ofReal_one,one_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [add_mul,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
    congr 1
    rw [show (2 * ↑(Real.arctan x) * I) = ↑(Real.arctan x)*I + ↑(Real.arctan x)*I by ring,
      Complex.exp_add,pow_two]
  have hc : (Real.cos a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩).ne'
  have hplus : u⁻¹ + u = 2*(Real.cos a : ℂ) := by rw [hu2,hu1]; ring
  have hminus : I*(u⁻¹-u) = 2*(Real.sin a : ℂ) := by
    rw [hu2,hu1]
    linear_combination -(2*(Real.sin a : ℂ))*Complex.I_sq
  have hne : 1+u^2 ≠ 0 := by
    intro h
    have hh : u*(u⁻¹+u) = 0 := by rw [mul_add,mul_inv_cancel₀ hu,← sq,h]
    rw [hplus] at hh; exact (mul_ne_zero hu (mul_ne_zero (by norm_num) hc)) hh
  rw [hθ,sub_neg_eq_add,div_eq_iff hne]
  have he : I*(u⁻¹-u) = (x : ℂ)*(u⁻¹+u) := by
    rw [hplus,hminus,hs,Complex.ofReal_mul]; ring
  have hh := congrArg (fun z : ℂ => z*u) he
  change (I*(u⁻¹-u))*u = ((x : ℂ)*(u⁻¹+u))*u at hh
  linear_combination (norm := (field_simp [hu]; ring)) hh

end BelgianChocolate.NormalizationCenter

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Metric Filter Topology BelgianChocolate.SlitSquareRoot

noncomputable def halfPlaneDiskChart (α : ℝ) (G : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun z ↦ G (I * (1+z)/(1-z))) 1 (upperBankEnd α)

theorem halfPlaneDiskChart_regular {α : ℝ} {G : ℂ → ℂ} {z : ℂ} (hz : z ≠ 1) :
    halfPlaneDiskChart α G z = G (I * (1+z)/(1-z)) := by simp [halfPlaneDiskChart,hz]

theorem UnfoldedHalfPlaneChart.centered_disk_chart {α : ℝ} {G : ℂ → ℂ}
    (h : UnfoldedHalfPlaneChart α G) (hl : -1 < α) (hr : α < 0)
    (hc : G I = unfolding α 0) : CenteredUnfoldedChart α (halfPlaneDiskChart α G) := by
  let K := fun z : ℂ ↦ I*(1+z)/(1-z)
  let F := halfPlaneDiskChart α G
  have hreg {z : ℂ} (hz : z ≠ 1) : F z = G (K z) := halfPlaneDiskChart_regular hz
  have h1 : F 1 = upperBankEnd α := by simp [F,halfPlaneDiskChart]
  have hn {z : ℂ} (hz : z ∈ ball 0 1) : z ≠ 1 := by
    rintro rfl
    simp at hz
  have hi : BijOn F (ball 0 1) (unfoldedDomain α) :=
    (h.interior_bij.comp TauCeti.bijOn_I_mul_one_add_div_one_sub_ball).congr (fun _ hz => (hreg (hn hz)).symm)
  have hd : DifferentiableOn ℂ F (ball 0 1) :=
    (h.holo.comp (fun _ hz => (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (hn hz)).differentiableAt.differentiableWithinAt)
        TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo).congr (fun _ hz => hreg (hn hz))
  have hcl : ContinuousOn F (closedBall 0 1) := by
    dsimp only [F, halfPlaneDiskChart]
    rw [continuousOn_update_iff]
    constructor
    · exact h.cont.comp (fun _ hz => (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hz.2).continuousAt.continuousWithinAt)
        TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo
    · intro _
      exact h.at_infty.comp TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsWithin_closedBall_sdiff_one
  have hpre : BijOn F (closedBall 0 1 \ {1}) (closure (unfoldedDomain α) \ {upperBankEnd α}) :=
    (h.closed_bij.comp TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff).congr
      (fun _ hz => (hreg hz.2).symm)
  have he1 : (1 : ℂ) ∈ closedBall 0 1 := by simp
  have heP : upperBankEnd α ∈ closure (unfoldedDomain α) :=
    frontier_subset_closure (upperBankEnd_mem_frontier hl hr)
  have hb := hpre.insert (a := (1 : ℂ)) (by simp [h1])
  rw [h1] at hb
  have hf1 : insert 1 (closedBall (0 : ℂ) 1 \ {1}) = closedBall 0 1 := by ext; simp_all
  have hfP : insert (upperBankEnd α) (closure (unfoldedDomain α) \ {upperBankEnd α}) = closure (unfoldedDomain α) := by ext; simp_all
  rw [hf1,hfP] at hb
  refine ⟨by simpa [halfPlaneDiskChart] using hc,hd,hi,hcl,hb,?_⟩
  have hf := TauCeti.image_frontier_eq_frontier_image isOpen_ball
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd hi.injOn
    (by simpa only [closure_ball _ one_ne_zero] using hcl) (fun _ _ => rfl)
  rw [frontier_ball _ one_ne_zero,hi.image_eq] at hf
  rw [← hf]; exact (hb.injOn.mono sphere_subset_closedBall).bijOn_image

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitHarmonicMeasure
open Complex Set Metric MeasureTheory Filter
open BelgianChocolate.SlitBoundaryGeometry BelgianChocolate.SlitSquareRoot
open BelgianChocolate.SlitStarConvex BelgianChocolate.NormalizationCenter

private theorem circle_at_angle_ne_one (x : ℝ) : circleMap 0 1 (cayleyAngle x) ≠ 1 := by
  intro he
  have he0 : circleMap (0 : ℂ) 1 (cayleyAngle x) = circleMap 0 1 0 := by rw [he]; simp [circleMap]
  have hb := cayleyAngle_mem x
  have ht := eq_of_circleMap_eq (by norm_num : (1 : ℝ) ≠ 0)
    ((by rw [sub_zero,abs_of_pos hb.1]; exact hb.2 : |cayleyAngle x - 0| < 2*Real.pi)) he0
  exact hb.1.ne' ht

private theorem upper_pos {w : ℂ} (hw : w ∈ MarkedRealAxis.curvedEdge) : 0 < w.im := by
  obtain ⟨θ,hθ,rfl⟩ := hw
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    Complex.exp_im, Complex.mul_I_re, neg_zero, Real.exp_zero, Complex.I_im, mul_one, one_mul]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

/-- With the source center at i, each ray on the marked real line has the
angular length given by the Cayley prevertex. -/
theorem centered_prevertex_masses {α q r : ℝ} {G : ℂ → ℂ}
    (hl : -1 < α) (hr : α < 0) (h : UnfoldedHalfPlaneChart α G)
    (hq : G (q : ℂ) = lowerBankEnd α) (hR : G (r : ℂ) = rightEnd α) :
    a α (halfPlaneDiskChart α G) = (2*Real.pi - cayleyAngle r)/(2*Real.pi) ∧
    b α (halfPlaneDiskChart α G) = cayleyAngle q/(2*Real.pi) := by
  let F := halfPlaneDiskChart α G
  have hqr := h.prevertex_order hl hr hq hR
  obtain ⟨hbank,-,-⟩ := h.trace_three_sides hl hr hq hR
  obtain ⟨-,hlower,hupper⟩ := h.folded_three_sides hl hr hq hR
  have bank {x : ℝ} (hx : x < q) : folding α (G (x : ℂ)) ∈ negativeSlit α := by
    rw [← folding_image_bankPath hl]; exact ⟨_, hbank x hx,rfl⟩
  have he (x : ℝ) : physicalAngle α F (cayleyAngle x) = folding α (G (x : ℂ)) := by
    unfold physicalAngle F
    rw [halfPlaneDiskChart_regular (circle_at_angle_ne_one x),cayley_circle_at_angle]
  have hs (x : ℝ) (hxq : x ≠ q) (hxr : x ≠ r) :
      (physicalAngle α F (cayleyAngle x) ∈ MarkedRealAxis.curvedEdge ↔ r < x) ∧
      (physicalAngle α F (cayleyAngle x) ∈ negativeSlit α ↔ x < q) := by
    rw [he]
    by_cases hx : x < q
    · have hb := bank hx
      exact ⟨iff_of_false (fun hu => (upper_pos hu).ne' hb.1) (by linarith), iff_of_true hb hx⟩
    by_cases hy : r < x
    · have hu := hupper x hy
      exact ⟨iff_of_true hu hy,iff_of_false (fun hb => (upper_pos hu).ne' hb.1) hx⟩
    have hmid := (hlower x ⟨lt_of_le_of_ne (le_of_not_gt hx) hxq.symm, lt_of_le_of_ne (le_of_not_gt hy) hxr⟩).2
    exact ⟨iff_of_false (fun hu => hmid.not_gt (upper_pos hu)) hy, iff_of_false (fun hb => hmid.ne hb.1) hx⟩
  have hae : ∀ᵐ θ : ℝ, (θ ∈ angularSet α F MarkedRealAxis.curvedEdge ↔ θ ∈ Ioo (cayleyAngle r) (2*Real.pi)) ∧
      (θ ∈ angularSet α F (negativeSlit α) ↔ θ ∈ Ioo 0 (cayleyAngle q)) := by
    filter_upwards [Measure.ae_ne volume (2*Real.pi), Measure.ae_ne volume (cayleyAngle q),Measure.ae_ne volume (cayleyAngle r)] with θ ht hq' hr'
    by_cases hθ : θ ∈ Ioo 0 (2*Real.pi)
    · obtain ⟨x,_,rfl⟩ := cayleyAngle_surjOn hθ
      have hh := hs x (fun heq => hq' (heq ▸ rfl)) (fun heq => hr' (heq ▸ rfl))
      simp only [angularSet, mem_inter_iff, mem_Ioc, mem_preimage, mem_Ioo, hθ.1, hθ.2.le,hθ.2,
        and_self, true_and, and_true, hh.1,hh.2, cayleyAngle_strictMono.lt_iff_lt]
    · have h0 : θ ∉ Ioc 0 (2*Real.pi) := fun hh => hθ ⟨hh.1,lt_of_le_of_ne hh.2 ht⟩
      have h1 : θ ∉ Ioo (cayleyAngle r) (2*Real.pi) := fun hh => hθ ⟨(cayleyAngle_mem r).1.trans hh.1,hh.2⟩
      have h2 : θ ∉ Ioo 0 (cayleyAngle q) := fun hh => hθ ⟨hh.1,hh.2.trans (cayleyAngle_mem q).2⟩
      simp [angularSet,h0,h1,h2]
  have ma : volume (angularSet α F MarkedRealAxis.curvedEdge) = volume (Ioo (cayleyAngle r) (2*Real.pi)) :=
    measure_congr (hae.mono fun _ hh => propext hh.1)
  have mb : volume (angularSet α F (negativeSlit α)) = volume (Ioo 0 (cayleyAngle q)) :=
    measure_congr (hae.mono fun _ hh => propext hh.2)
  change (_ / _ = _ ∧ _ / _ = _)

  change (volume (angularSet α F _)).toReal / _ = _ ∧ (volume (angularSet α F _)).toReal / _ = _
  rw [ma,mb,Real.volume_Ioo,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (cayleyAngle_mem r).2.le),
    sub_zero,ENNReal.toReal_ofReal (cayleyAngle_mem q).1.le]
  exact ⟨rfl,rfl⟩

end BelgianChocolate.SlitHarmonicMeasure

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Filter Metric Topology
open BelgianChocolate.NormalizationCenter BelgianChocolate.HarmonicComparison
open BelgianChocolate.SlitHarmonicMeasure BelgianChocolate.SlitSquareRoot

private theorem measurable_curvedEdge : MeasurableSet MarkedRealAxis.curvedEdge := by
  have he : MarkedRealAxis.curvedEdge = range upperArc \ {(1 : ℂ),-1} := by
    rw [range_upperArc]
    ext z
    constructor
    · intro hz
      refine ⟨Or.inr hz,?_⟩
      obtain ⟨θ,hθ,rfl⟩ := hz
      have hi : 0 < ((Real.exp (-Real.sqrt (θ*(Real.pi-θ))) : ℂ) * cexp ((θ : ℂ)*I)).im := by
        simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
          Complex.exp_im, Complex.mul_I_re, neg_zero, Real.exp_zero, Complex.I_im, mul_one, one_mul]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      rintro (hz | hz)
      · rw [hz] at hi; simp at hi
      · change _ = -1 at hz
        rw [hz] at hi; simp at hi
    · exact fun hz => hz.1.resolve_left hz.2
  rw [he]
  exact (isCompact_range upperArc.continuous).isClosed.measurableSet.diff (by measurability)

private theorem measurable_slit (α : ℝ) : MeasurableSet (SlitStarConvex.negativeSlit α) :=
  ((isClosed_eq continuous_im continuous_const).inter
    ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const))).measurableSet

/-- The boundary-normalized physical chart transports the two centered slit
masses to the explicit half-plane ray distribution at the preimage of zero. -/
theorem normalized_chart_ray_masses {α : ℝ} {F H : ℂ → ℂ}
    (hl : -1 < α) (hr : α < 0) (hF : CenteredUnfoldedChart α F)
    (hH : UnfoldedHalfPlaneChart α H) (hQ : H (-2) = lowerBankEnd α)
    (hR : H 2 = rightEnd α) {p : ℂ} (hp : p ∈ comparisonHalfDisk) (hz : physicalDiskChart α H p = 0) :
    a α F = leftWeight p ∧ b α F = rightWeight p ∧ d α F = arcWeight p := by
  let w := joukowski p
  let c := -w.re
  let s := -w.im
  have hp' : p ∈ UpperHalfDisk.domain := by simpa only [comparisonHalfDisk_eq_norm,UpperHalfDisk.domain] using hp
  have hp0 : p ≠ 0 := by rintro rfl; exact (lt_irrefl 0) hp'.2
  have hs : 0 < s := neg_pos.mpr (joukowski_mapsTo hp')
  have hw : (s : ℂ)*I + c = -w := by apply Complex.ext <;> simp [s,c,Complex.mul_re,Complex.mul_im]
  let G := fun z : ℂ => H ((s : ℂ)*z + c)
  have hG : UnfoldedHalfPlaneChart α G := hH.precomp_affine hs
  have h0 : G I = unfolding α 0 := by
    change H ((s : ℂ)*I+c) = _
    rw [hw, ← hz, physicalDiskChart_of_ne_zero hp0,rawPhysicalChart,unfolding_folding_of_re_pos]
    exact (hH.interior_bij.mapsTo (negJ_bij.mapsTo hp)).1
  have hC := hG.centered_disk_chart hl hr h0
  let q := (-2-c)/s
  let r := (2-c)/s
  have hq : G (q : ℂ) = lowerBankEnd α := by
    change H _ = _
    convert hQ using 2
    dsimp [q]; push_cast; field_simp [hs.ne']; ring
  have hr' : G (r : ℂ) = rightEnd α := by
    change H _ = _
    convert hR using 2
    dsimp [r]; push_cast; field_simp [hs.ne']; ring
  obtain ⟨ha,hb⟩ := centered_prevertex_masses hl hr hG hq hr'
  have hA : a α F = leftWeight p := by
    calc
      _ = a α (halfPlaneDiskChart α G) := mass_chart_independent hF hC measurable_curvedEdge
      _ = _ := by
        rw [ha]
        unfold leftWeight rayCDF cayleyAngle
        have he : (-2 - (joukowski p).re) / -(joukowski p).im = -r := by dsimp [r,c,s,w]; ring
        rw [he, Real.arctan_neg]
        field_simp [Real.pi_ne_zero]; ring
  have hB : b α F = rightWeight p := by
    calc
      _ = b α (halfPlaneDiskChart α G) := mass_chart_independent hF hC (measurable_slit α)
      _ = _ := by
        rw [hb]
        unfold rightWeight rayCDF cayleyAngle
        have he : (2 - (joukowski p).re) / -(joukowski p).im = -q := by dsimp [q,c,s,w]; ring
        rw [he, Real.arctan_neg]
        field_simp [Real.pi_ne_zero]; ring
  refine ⟨hA,hB,?_⟩
  have hsum := a_add_b_add_d hF hl hr
  rw [hA,hB] at hsum
  unfold leftWeight rightWeight at hsum
  unfold arcWeight; linarith

theorem exists_candidate_of_balanced_slit {α : ℝ} {F : ℂ → ℂ}
    (hl : -1 < α) (hr : α < 0) (hF : CenteredUnfoldedChart α F) (hbal : a α F = b α F) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ Φ : ℂ → ℂ, BijOn Φ comparisonHalfDisk (candidateSlit α) ∧ ComparisonCandidate t Φ ∧
      Tendsto (fun z => unfolding α (Φ z)) (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝 ((Real.sqrt (1+α) : ℂ)*I)) ∧
      d α F = (4/Real.pi)*Real.arctan t ∧ Real.cos ((Real.pi/2)*d α F) = (1-t^2)/(1+t^2) := by
  obtain ⟨H,hH,hQ,hR,hbank,hlower,hupper⟩ := exists_normalized_physical_chart hl hr
  have hbij := physicalDiskChart_bij hH
  have hz : (0 : ℂ) ∈ candidateSlit α := by
    refine ⟨zero_mem_radialDomain, ?_⟩
    intro h
    exact hr.not_ge (by simpa using h.2.2)
  obtain ⟨p,hp,h0⟩ := hbij.surjOn hz
  obtain ⟨ha,hb,hd⟩ := normalized_chart_ray_masses hl hr hF hH hQ hR hp h0
  have hp' : p ∈ UpperHalfDisk.domain := by simpa only [comparisonHalfDisk_eq_norm,UpperHalfDisk.domain] using hp
  obtain ⟨t,ht,hpt,hat,hcos⟩ := exact_marked_parameters hp' (ha.symm.trans (hbal.trans hb))
  refine ⟨t,ht,_,hbij,physicalDiskChart_comparisonCandidate hl hr hH hR hbank hlower hupper
    (by rw [hpt] at h0; exact h0),hH.unfolding_folded_extension_at_zero,hd.trans hat,?_⟩
  rwa [hd]

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set BelgianChocolate.SlitHarmonicMeasure BelgianChocolate.HarmonicComparison
open BelgianChocolate.CandidateReflection

end BelgianChocolate.SlitBoundaryGeometry
