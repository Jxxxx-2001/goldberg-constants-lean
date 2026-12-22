import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

/-! The logarithmic coordinate used for the candidate and the competing lift. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology

/-- The Cayley quotient sending the unit disc into the right half plane. -/
noncomputable def comparisonQuotient (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- The logarithmic coordinate of the harmonic comparison. -/
noncomputable def comparisonLog (w : ℂ) : ℂ := Complex.log (comparisonQuotient w)

theorem comparisonQuotient_re (w : ℂ) :
    (comparisonQuotient w).re = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  rw [comparisonQuotient, Complex.div_re, ← add_div, Complex.normSq_apply w]
  congr 1
  simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, zero_add, zero_sub]; ring

theorem comparisonQuotient_im (w : ℂ) : (comparisonQuotient w).im = (2 * w.im) / Complex.normSq (1 - w) := by
  rw [comparisonQuotient, Complex.div_im, ← sub_div]
  congr 1
  simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, zero_add, zero_sub]; ring

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have heq : w = 1 := (sub_eq_zero.mp h).symm
  simp [heq] at hw

theorem comparisonQuotient_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (comparisonQuotient w).re := by
  rw [comparisonQuotient_re, ← Complex.sq_norm w]
  apply div_pos
  · nlinarith [norm_nonneg w]
  · exact Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hw)

theorem differentiableOn_comparisonLog : DifferentiableOn ℂ comparisonLog (ball 0 1) := by
  have hA : DifferentiableOn ℂ (fun w : ℂ ↦ 1 + w) (ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).add differentiableOn_id
  have hB : DifferentiableOn ℂ (fun w : ℂ ↦ 1 - w) (ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
  have hQ : DifferentiableOn ℂ comparisonQuotient (ball 0 1) := by
    change DifferentiableOn ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) (ball 0 1)
    exact hA.div hB (fun _ hz ↦ one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz))
  change DifferentiableOn ℂ (fun w ↦ Complex.log (comparisonQuotient w)) (ball 0 1)
  exact hQ.clog (fun _ hz ↦ Complex.mem_slitPlane_iff.mpr
    (Or.inl (comparisonQuotient_re_pos (mem_ball_zero_iff.mp hz))))

@[simp] theorem comparisonLog_zero : comparisonLog 0 = 0 := by simp [comparisonLog, comparisonQuotient]

theorem abs_im_comparisonLog_lt {w : ℂ} (hw : ‖w‖ < 1) :
    |(comparisonLog w).im| < Real.pi / 2 := by
  rw [comparisonLog, Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
  exact Or.inl (comparisonQuotient_re_pos hw)

theorem im_comparisonLog_eq_zero_of_im_eq_zero {w : ℂ} (hw : ‖w‖ < 1)
    (hwi : w.im = 0) : (comparisonLog w).im = 0 := by
  rw [comparisonLog, Complex.log_im, Complex.arg_eq_zero_iff]
  exact ⟨(comparisonQuotient_re_pos hw).le, by simp [comparisonQuotient_im, hwi]⟩

/-- At a point of the open lower semicircle the coordinate has a continuous
local boundary value, with imaginary part equal to `-π/2`. -/
theorem tendsto_im_comparisonLog_at_lowerCircle {w : ℂ} (hw : ‖w‖ = 1) (hwi : w.im < 0) :
    Tendsto (fun z ↦ (comparisonLog z).im) (𝓝 w) (𝓝 (-(Real.pi / 2))) := by
  have hd : (1 : ℂ) - w ≠ 0 := by
    intro h
    have heq : w = 1 := (sub_eq_zero.mp h).symm
    simp [heq] at hwi
  have hQi : (comparisonQuotient w).im < 0 := by
    rw [comparisonQuotient_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hd)
  have hQr : (comparisonQuotient w).re = 0 := by
    rw [comparisonQuotient_re, ← Complex.sq_norm w, hw]; simp
  have hA : ContinuousAt (fun z : ℂ ↦ 1 + z) w := continuousAt_const.add continuousAt_id
  have hB : ContinuousAt (fun z : ℂ ↦ 1 - z) w := continuousAt_const.sub continuousAt_id
  have hQ : ContinuousAt comparisonQuotient w := by
    change ContinuousAt (fun z : ℂ ↦ (1 + z) / (1 - z)) w; exact hA.div hB hd
  have hK : ContinuousAt comparisonLog w := by
    change ContinuousAt (fun z ↦ Complex.log (comparisonQuotient z)) w
    exact hQ.clog (Complex.mem_slitPlane_iff.mpr (Or.inr hQi.ne))
  have him : (comparisonLog w).im = -(Real.pi / 2) := by
    rw [comparisonLog, Complex.log_im, Complex.arg_eq_neg_pi_div_two_iff]; exact ⟨hQr, hQi⟩
  have hKIm : ContinuousAt (Complex.im ∘ comparisonLog) w := Complex.continuous_im.continuousAt.comp hK
  have hvalue : (Complex.im ∘ comparisonLog) w = -(Real.pi / 2) := him
  rw [← hvalue]; exact hKIm.tendsto

theorem injOn_comparisonLog : InjOn comparisonLog (ball (0 : ℂ) 1) := by
  intro x hx y hy heq
  have hxn := mem_ball_zero_iff.mp hx
  have hyn := mem_ball_zero_iff.mp hy
  have hQne {w : ℂ} (hw : ‖w‖ < 1) : comparisonQuotient w ≠ 0 := by
    intro he
    have hr := comparisonQuotient_re_pos hw
    simp [he] at hr
  have hQ : comparisonQuotient x = comparisonQuotient y := by
    simpa only [comparisonLog, Complex.exp_log (hQne hxn), Complex.exp_log (hQne hyn)]
      using congrArg Complex.exp heq
  have hcross := (div_eq_div_iff (one_sub_ne_zero_of_norm_lt_one hxn)
    (one_sub_ne_zero_of_norm_lt_one hyn)).mp hQ
  linear_combination (1 / 2 : ℂ) * hcross

/-- The candidate on the lower unit semicircle and any interior competitor
give the pointwise lower boundary estimate on the open outer arc. The
competitor need not have a boundary value there. -/
theorem im_comparisonLog_difference_lower_at_lowerCircle {f g : ℂ → ℂ} {ξ p : ℂ}
    (hg : Tendsto g (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 p)) (hp : ‖p‖ = 1) (hpi : p.im < 0)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1) :
    ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d →
      -ε ≤ (comparisonLog (f z) - comparisonLog (g z)).im := by
  intro ε hε
  have hlim := (tendsto_im_comparisonLog_at_lowerCircle hp hpi).comp hg
  have hnear : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] ξ, (comparisonLog (g z)).im < -(Real.pi / 2) + ε :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨d, hd, hbound⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnear
  refine ⟨d, hd, ?_⟩
  intro z hz hdist
  have hlow := (abs_lt.mp (abs_im_comparisonLog_lt (hf z hz))).1
  have hu := hbound ⟨mem_ball.mpr hdist, hz⟩
  rw [Complex.sub_im]; linarith

/-- At ordinary points of the open positive segment the two lift values are
real and lie in the disc, so the imaginary part of the difference tends to zero. -/
theorem im_comparisonLog_difference_lower_at_realValues {f g : ℂ → ℂ} {ξ p q : ℂ}
    (hf : Tendsto f (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 p)) (hg : Tendsto g (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 q))
    (hp : ‖p‖ < 1) (hpi : p.im = 0) (hq : ‖q‖ < 1) (hqi : q.im = 0) :
    ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d →
      -ε ≤ (comparisonLog (f z) - comparisonLog (g z)).im := by
  have hcont {w : ℂ} (hw : ‖w‖ < 1) : ContinuousAt comparisonLog w :=
    differentiableOn_comparisonLog.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
  have hf' := (hcont hp).tendsto.comp hf
  have hg' := (hcont hq).tendsto.comp hg
  have hlim : Tendsto (fun z ↦ (comparisonLog (f z) - comparisonLog (g z)).im)
      (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 0) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp (hf'.sub hg')
    rwa [Complex.sub_im, im_comparisonLog_eq_zero_of_im_eq_zero hp hpi,
      im_comparisonLog_eq_zero_of_im_eq_zero hq hqi, sub_zero] at h
  intro ε hε
  have hnear : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] ξ, -ε < (comparisonLog (f z) - comparisonLog (g z)).im :=
    hlim.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))
  obtain ⟨d, hd, hbound⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnear
  exact ⟨d, hd, fun z hz hdist ↦ (hbound ⟨mem_ball.mpr hdist, hz⟩).le⟩

end BelgianChocolate.HarmonicComparison

/-! The strict outer-arc comparison after shrinking the competing source. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology
open scoped Topology

/-- The source half-disc used for the two holomorphic lifts. -/
noncomputable def comparisonHalfDisk : Set ℂ := ball 0 1 ∩ {z | 0 < z.im}

/-- The open outer arc of the source half-disc. -/
def comparisonOuterArc : Set ℂ := {z | ‖z‖ = 1 ∧ 0 < z.im}

theorem comparisonHalfDisk_eq_norm : comparisonHalfDisk = {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := by
  ext z
  simp [comparisonHalfDisk]

theorem isOpen_comparisonHalfDisk : IsOpen comparisonHalfDisk :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

private theorem norm_scaled (r : ℝ) (hr : 0 < r) (z : ℂ) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by simp [abs_of_pos hr]

private theorem im_scaled (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp [Complex.mul_im]

theorem scale_halfDisk_mem {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {z : ℂ} (hz : z ∈ comparisonHalfDisk) : (r : ℂ) * z ∈ comparisonHalfDisk := by
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · rw [norm_scaled r hr]
    exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz.1)).trans_le hr'
  · change 0 < ((r : ℂ) * z).im
    rw [im_scaled]; exact mul_pos hr hz.2

theorem scale_outerArc_mem {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {z : ℂ} (hz : z ∈ comparisonOuterArc) : (r : ℂ) * z ∈ comparisonHalfDisk := by
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · simpa only [norm_scaled r hr, hz.1, mul_one] using hr'
  · change 0 < ((r : ℂ) * z).im
    rw [im_scaled]; exact mul_pos hr hz.2

theorem shrunkLift_norm_lt_one {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {η φ : ℂ → ℂ} (hη : MapsTo η (ball 0 1) comparisonHalfDisk) (hφ : MapsTo φ comparisonHalfDisk (ball 0 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖φ ((r : ℂ) * η z)‖ < 1 :=
  fun _ hz => mem_ball_zero_iff.mp (hφ (scale_halfDisk_mem hr hr' (hη hz)))

theorem differentiableOn_shrunkLift {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {η φ : ℂ → ℂ} (hη : DifferentiableOn ℂ η (ball 0 1)) (hmap : MapsTo η (ball 0 1) comparisonHalfDisk)
    (hφ : DifferentiableOn ℂ φ comparisonHalfDisk) :
    DifferentiableOn ℂ (fun z => φ ((r : ℂ) * η z)) (ball 0 1) :=
  hφ.comp (hη.const_mul (r : ℂ)) (fun _ hz => scale_halfDisk_mem hr hr' (hmap hz))

/-- The normalized disc center `it_s` shrinks to the competitor center `it`. -/
theorem shrunk_center {t ts : ℝ} (hts : 0 < ts) :
    ((t / ts : ℝ) : ℂ) * ((ts : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
  have htsc : (ts : ℂ) ≠ 0 := by exact_mod_cast hts.ne'
  rw [Complex.ofReal_div]
  field_simp

theorem shrunkLift_zero {t ts : ℝ} (hts : 0 < ts) {η φ : ℂ → ℂ}
    (hη : η 0 = (ts : ℂ) * Complex.I) (hφ : φ ((t : ℂ) * Complex.I) = 0) :
    φ (((t / ts : ℝ) : ℂ) * η 0) = 0 := by
  rwa [hη, shrunk_center hts]

/-- A closed-disc trace of the candidate on the lower unit circle has limiting
imaginary coordinate (-π/2). Any interior trace of the competitor gives a
strictly positive limiting difference. -/
theorem tendsto_im_difference_of_interior_and_lowerCircle {f g : ℂ → ℂ} {ζ l p : ℂ}
    (hf : Tendsto f (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 l)) (hg : Tendsto g (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 p))
    (hl : ‖l‖ < 1) (hp : ‖p‖ = 1) (hpi : p.im < 0) :
    Tendsto (fun z => (comparisonLog (f z) - comparisonLog (g z)).im)
      (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 ((comparisonLog l).im + Real.pi / 2)) := by
  have hk : ContinuousAt comparisonLog l := differentiableOn_comparisonLog.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hl))
  have hf' : Tendsto (fun z => (comparisonLog (f z)).im) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 (comparisonLog l).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (hk.tendsto.comp hf)
  have hg' := (tendsto_im_comparisonLog_at_lowerCircle hp hpi).comp hg
  simpa only [Complex.sub_im, sub_neg_eq_add, Function.comp_def] using hf'.sub hg'

/-- If the scale is strictly below one, an open source outer-arc point
becomes interior. The resulting limiting value of the imaginary difference
has a positive margin. -/
theorem shrunk_outerArc_strict_limit {r : ℝ} (hr : 0 < r) (hr' : r < 1) {η φ g : ℂ → ℂ} {ζ q p : ℂ}
    (hη : Tendsto η (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 q)) (hq : q ∈ comparisonOuterArc)
    (hφ : ContinuousOn φ comparisonHalfDisk) (hmap : MapsTo φ comparisonHalfDisk (ball 0 1))
    (hg : Tendsto g (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 p)) (hp : ‖p‖ = 1) (hpi : p.im < 0) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun z => (comparisonLog (φ ((r : ℂ) * η z)) - comparisonLog (g z)).im)
      (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 m) := by
  have hqr := scale_outerArc_mem hr hr' hq
  have hf : Tendsto (fun z => φ ((r : ℂ) * η z)) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 (φ ((r : ℂ) * q))) := by
    have hlim : Tendsto (fun z => (r : ℂ) * η z)
        (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 ((r : ℂ) * q)) := tendsto_const_nhds.mul hη
    exact (hφ.continuousAt (isOpen_comparisonHalfDisk.mem_nhds hqr)).tendsto.comp hlim
  have hl := mem_ball_zero_iff.mp (hmap hqr)
  refine ⟨_, ?_, tendsto_im_difference_of_interior_and_lowerCircle hf hg hl hp hpi⟩
  have hlow := (abs_lt.mp (abs_im_comparisonLog_lt hl)).1
  linarith

/-- Equality of the two lifts on the disc is inconsistent with a strictly
shrunk competitor at a tracked outer-arc point. -/
theorem shrunk_outerArc_not_eqOn {r : ℝ} (hr : 0 < r) (hr' : r < 1) {η φ g : ℂ → ℂ} {ζ q p : ℂ} (hζ : ‖ζ‖ = 1)
    (hη : Tendsto η (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 q)) (hq : q ∈ comparisonOuterArc)
    (hφ : ContinuousOn φ comparisonHalfDisk) (hmap : MapsTo φ comparisonHalfDisk (ball 0 1))
    (hg : Tendsto g (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 p)) (hp : ‖p‖ = 1) (hpi : p.im < 0) :
    ¬ EqOn (fun z => φ ((r : ℂ) * η z)) g (ball 0 1) := by
  intro heq
  have hne : NeBot (𝓝[ball (0 : ℂ) 1] ζ) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]; exact mem_closedBall_zero_iff.mpr hζ.le
  let _ : NeBot (𝓝[ball (0 : ℂ) 1] ζ) := hne
  obtain ⟨m, hm, hlim⟩ := shrunk_outerArc_strict_limit hr hr' hη hq hφ hmap hg hp hpi
  have hevent : (fun _ : ℂ => (0 : ℝ)) =ᶠ[𝓝[ball (0 : ℂ) 1] ζ]
      (fun z => (comparisonLog (φ ((r : ℂ) * η z)) - comparisonLog (g z)).im) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have he : φ ((r : ℂ) * η z) = g z := heq hz
    rw [he, sub_self, Complex.zero_im]
  have hzero := tendsto_const_nhds.congr' hevent
  exact hm.ne' (tendsto_nhds_unique hlim hzero)

/-- The manuscript comparison at (r=t/t_s) forces equality of the source
parameters once equality of the two lifts has been obtained. -/
theorem eq_parameter_of_outerArc_comparison {t ts : ℝ} (ht : 0 < t) (hts : 0 < ts) (hle : t ≤ ts)
    {η φ g : ℂ → ℂ} {ζ q p : ℂ} (hζ : ‖ζ‖ = 1) (hη : Tendsto η (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 q))
    (hq : q ∈ comparisonOuterArc)
    (hφ : ContinuousOn φ comparisonHalfDisk) (hmap : MapsTo φ comparisonHalfDisk (ball 0 1))
    (hg : Tendsto g (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 p)) (hp : ‖p‖ = 1) (hpi : p.im < 0)
    (heq : EqOn (fun z => φ (((t / ts : ℝ) : ℂ) * η z)) g (ball 0 1)) : t = ts := by
  by_contra hne
  have hr := div_pos ht hts
  have hr' := (div_lt_one hts).2 (lt_of_le_of_ne hle hne)
  exact (shrunk_outerArc_not_eqOn hr hr' hζ hη hq hφ hmap hg hp hpi) heq

/-- Substituting the common source parameter and using surjectivity of the
centered chart transfers equality to the actual source half-disc. -/
theorem pullback_lift_eqOn_of_eq_parameter {t ts : ℝ} (hts : 0 < ts) (he : t = ts)
    {η φ Φ : ℂ → ℂ} (hη : SurjOn η (ball 0 1) comparisonHalfDisk)
    (heq : EqOn (fun z => φ (((t / ts : ℝ) : ℂ) * η z)) (fun z => Φ (η z)) (ball 0 1)) :
    EqOn φ Φ comparisonHalfDisk := by
  intro q hq
  obtain ⟨z, hz, rfl⟩ := hη hq
  have h : φ (((t / ts : ℝ) : ℂ) * η z) = Φ (η z) := heq hz
  rwa [he, div_self hts.ne', Complex.ofReal_one, one_mul] at h

/-- Closed-disc boundary data for the chart and candidate suffice to exhibit
an actual tracked outer-arc point and rule out a strictly smaller source
parameter. The conclusion includes equality of the unscaled lifts. -/
theorem eq_parameter_and_lifts_of_closedDisc_comparison
    {t ts : ℝ} (ht : 0 < t) (hts : 0 < ts) (hle : t ≤ ts) {η φ Φ : ℂ → ℂ}
    (hηsurj : SurjOn η (ball 0 1) comparisonHalfDisk) (hηouter : SurjOn η (sphere 0 1) comparisonOuterArc)
    (hηcont : ContinuousOn η (closedBall 0 1)) (hΦcont : ContinuousOn (fun z => Φ (η z)) (closedBall 0 1))
    (hΦouter : MapsTo Φ comparisonOuterArc {p | ‖p‖ = 1 ∧ p.im < 0})
    (hφcont : ContinuousOn φ comparisonHalfDisk) (hφmap : MapsTo φ comparisonHalfDisk (ball 0 1))
    (heq : EqOn (fun z => φ (((t / ts : ℝ) : ℂ) * η z)) (fun z => Φ (η z)) (ball 0 1)) :
    t = ts ∧ EqOn φ Φ comparisonHalfDisk := by
  have hi : Complex.I ∈ comparisonOuterArc := ⟨by simp, by simp⟩
  obtain ⟨z, hz, hzi⟩ := hηouter hi
  have hnorm : ‖z‖ = 1 := by simpa [mem_sphere, Complex.dist_eq] using hz
  have hzcl : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hnorm.le
  have houter : η z ∈ comparisonOuterArc := hzi ▸ hi
  have htarget := hΦouter houter
  have hηlim : Tendsto η (𝓝[ball (0 : ℂ) 1] z) (𝓝 (η z)) := (hηcont z hzcl).mono ball_subset_closedBall
  have hΦlim : Tendsto (fun w => Φ (η w)) (𝓝[ball (0 : ℂ) 1] z) (𝓝 (Φ (η z))) :=
    (hΦcont z hzcl).mono ball_subset_closedBall
  have he := eq_parameter_of_outerArc_comparison ht hts hle hnorm hηlim houter
    hφcont hφmap hΦlim htarget.1 htarget.2 heq
  exact ⟨he, pullback_lift_eqOn_of_eq_parameter hts he hηsurj heq⟩

end BelgianChocolate.HarmonicComparison

/-! The source half-disc has a real diameter and one open semicircle on its boundary. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Metric Set

/-- The closure of the source half-disc is the closed upper half of the unit disc. -/
theorem closure_comparisonHalfDisk : closure comparisonHalfDisk = {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := by
  apply Subset.antisymm
  · have hclosed : IsClosed {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
    apply closure_minimal ?_ hclosed
    rw [comparisonHalfDisk_eq_norm]; exact fun _ hz => ⟨hz.1.le, hz.2.le⟩
  · intro z hz
    let p : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I
    have hpn : ‖p‖ < 1 := by norm_num [p]
    have hpi : 0 < p.im := by norm_num [p, Complex.mul_im]
    have hseg : openSegment ℝ p z ⊆ comparisonHalfDisk := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      rw [comparisonHalfDisk_eq_norm]
      refine ⟨?_, ?_⟩
      · have hn : ‖a • p + b • z‖ ≤ a * ‖p‖ + b * ‖z‖ := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb] using
            norm_add_le (a • p) (b • z)
        exact hn.trans_lt (by
          have hlt := mul_lt_of_lt_one_right ha hpn
          have hle := mul_le_of_le_one_right hb.le hz.1
          linarith)
      · simp only [Complex.add_im, Complex.smul_im]
        exact add_pos_of_pos_of_nonneg (mul_pos ha hpi) (mul_nonneg hb.le hz.2)
    apply closure_mono hseg
    rw [closure_openSegment]; exact right_mem_segment ℝ p z

/-- Boundary points are either in the open upper semicircle or in the closed real diameter. -/
theorem frontier_comparisonHalfDisk : frontier comparisonHalfDisk =
      comparisonOuterArc ∪ Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  rw [isOpen_comparisonHalfDisk.frontier_eq, closure_comparisonHalfDisk, comparisonHalfDisk_eq_norm]
  ext z
  constructor
  · rintro ⟨hz, hnot⟩
    rcases eq_or_lt_of_le hz.2 with hi | hi
    · right
      have hreal : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [← hi]
      have hnorm : |z.re| ≤ 1 := by
        rw [← hreal] at hz; exact (by simpa using hz.1)
      exact ⟨z.re, abs_le.mp hnorm, hreal⟩
    · left
      refine ⟨eq_of_le_of_not_lt hz.1 ?_, hi⟩
      exact fun hlt => hnot ⟨hlt, hi⟩
  · rintro (⟨hn, hi⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨⟨hn.le, hi.le⟩, fun hc => hn.not_lt hc.1⟩
    · refine ⟨⟨?_, by simp⟩, ?_⟩
      · simpa using (abs_le.mpr hx)
      · intro hc
        exact (lt_irrefl 0) (by simpa using hc.2)

/-- The three seams of the physical boundary comparison. -/
def comparisonSeams : Set ℂ := {-1, 0, 1}

theorem comparisonSeams_finite : comparisonSeams.Finite := by
  unfold comparisonSeams; exact (finite_singleton _).insert _ |>.insert _

/-- Every frontier point outside the seams is on one of the three open arcs. -/
theorem frontier_comparisonHalfDisk_other {z : ℂ} (hz : z ∈ frontier comparisonHalfDisk)
    (hs : z ∉ comparisonSeams) :
    z ∈ comparisonOuterArc ∨ z ∈ Complex.ofReal '' Ioo (-1 : ℝ) 0 ∨ z ∈ Complex.ofReal '' Ioo (0 : ℝ) 1 := by
  rw [frontier_comparisonHalfDisk] at hz
  rcases hz with hh | ⟨x, hx, rfl⟩
  · exact Or.inl hh
  · right
    have hne₀ : x ≠ 0 := by intro h; subst x; apply hs; simp [comparisonSeams]
    have hne₁ : x ≠ 1 := by intro h; subst x; apply hs; simp [comparisonSeams]
    have hneNeg : x ≠ -1 := by intro h; subst x; apply hs; simp [comparisonSeams]
    rcases lt_or_gt_of_ne hne₀ with hneg | hpos
    · exact Or.inl ⟨x, ⟨lt_of_le_of_ne hx.1 hneNeg.symm, hneg⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hpos, lt_of_le_of_ne hx.2 hne₁⟩, rfl⟩

end BelgianChocolate.HarmonicComparison

/-! A centered Riemann chart for the physical source half-disc, including
the boundary extension and its injectivity. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology
open scoped Topology

theorem comparisonHalfDisk_convex : Convex ℝ comparisonHalfDisk :=
  (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

theorem comparisonHalfDisk_bounded : Bornology.IsBounded comparisonHalfDisk :=
  isBounded_ball.subset inter_subset_left

theorem central_point_mem_comparisonHalfDisk {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (t : ℂ) * Complex.I ∈ comparisonHalfDisk := by
  rw [comparisonHalfDisk_eq_norm]
  exact ⟨by simpa [abs_of_pos ht] using ht', by simpa [Complex.mul_im] using ht⟩

theorem comparisonHalfDisk_jordan : TauCeti.IsJordanDomain comparisonHalfDisk := by
  have hn : comparisonHalfDisk.Nonempty :=
    ⟨_, central_point_mem_comparisonHalfDisk (t := 1 / 2) (by norm_num) (by norm_num)⟩
  refine ⟨isOpen_comparisonHalfDisk, ⟨hn, comparisonHalfDisk_convex.isPreconnected⟩,
    comparisonHalfDisk_bounded, ?_⟩
  apply TauCeti.isJordanCurve_frontier_of_convex comparisonHalfDisk_convex
  · simpa only [isOpen_comparisonHalfDisk.interior_eq] using hn
  · exact comparisonHalfDisk_bounded

/-- Data of a conformal chart used for the marked three-arc comparison. -/
structure CenteredComparisonChart (t : ℝ) (η : ℂ → ℂ) : Prop where
  zero : η 0 = (t : ℂ) * Complex.I
  holomorphic : DifferentiableOn ℂ η (ball 0 1)
  interior_bij : BijOn η (ball 0 1) comparisonHalfDisk
  closed_continuous : ContinuousOn η (closedBall 0 1)
  closed_bij : BijOn η (closedBall 0 1) (closure comparisonHalfDisk)
  frontier_bij : BijOn η (sphere 0 1) (frontier comparisonHalfDisk)

theorem exists_centered_comparisonChart {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ η : ℂ → ℂ, CenteredComparisonChart t η := by
  have hJ := comparisonHalfDisk_jordan
  let _ : LocallyConnectedSpace (frontier comparisonHalfDisk) :=
    hJ.isJordanCurve_frontier.locallyConnectedSpace
  obtain ⟨η, hc, hd, hbij, hz⟩ :=
    TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier_of_mem
      hJ.isOpen hJ.isSimplyConnected hJ.isBounded (central_point_mem_comparisonHalfDisk ht ht')
  have hi : η '' ball 0 1 = comparisonHalfDisk := hbij.image_eq
  have hI : InjOn η (closedBall 0 1) :=
    TauCeti.injOn_closedBall_of_isJordanCurve_frontier (by norm_num) hd hbij.injOn
      (by rw [hi]; exact hJ.isBounded) (by rw [hi]; exact hJ.isJordanCurve_frontier) hc
      (fun _ _ => rfl)
  refine ⟨η, hz, hd, hbij, hc, ?_, ?_⟩
  · have h := TauCeti.bijOn_closure_closure_image (isBounded_ball (x := (0 : ℂ)) (r := 1))
      (by simpa only [closure_ball _ one_ne_zero] using hc) (fun _ _ => rfl)
      (by simpa only [closure_ball _ one_ne_zero] using hI)
    simpa only [closure_ball _ one_ne_zero, hi] using h
  · have hη := TauCeti.image_frontier_eq_frontier_image isOpen_ball
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd hbij.injOn
      (by simpa only [closure_ball _ one_ne_zero] using hc) (fun _ _ => rfl)
    rw [frontier_ball _ one_ne_zero, hi] at hη
    rw [← hη]; exact (hI.mono sphere_subset_closedBall).bijOn_image

/-- The chart sends a subset of the unit circle onto the actual open semicircular boundary of the half-disc. -/
theorem CenteredComparisonChart.outer_surjOn {t : ℝ} {η : ℂ → ℂ} (hη : CenteredComparisonChart t η) :
    SurjOn η (sphere 0 1) comparisonOuterArc := by
  intro q hq
  apply hη.frontier_bij.surjOn
  rw [frontier_comparisonHalfDisk]; exact Or.inl hq

end BelgianChocolate.HarmonicComparison
