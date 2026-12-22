import Goldberg.Chocolate.SlitHarmonicMeasure

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Metric Set MeasureTheory BelgianChocolate.SlitBoundaryGeometry BelgianChocolate.SlitSquareRoot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Harmonic measure of a closed neighborhood of the moving slit tip. -/
theorem mass_tip_ball_le {β ε : ℝ} {F : ℂ → ℂ} (he : 0 < ε) (h : CenteredUnfoldedChart β F) :
    mass β F (closedBall (β : ℂ) (ε^2)) ≤ (((2 * ε : ℝ) : ℂ) / ((ε : ℂ) + unfolding β 0)).re := by
  let H := fun z : ℂ => ((2 * ε : ℝ) : ℂ) / ((ε : ℂ) + F z)
  have hr {z : ℂ} (hz : z ∈ closedBall 0 1) : 0 ≤ (F z).re := by
    exact (closure_minimal (t := {u : ℂ | 0 ≤ u.re}) (fun (u : ℂ) (hu : u ∈ unfoldedDomain β) => hu.1.le)
      (isClosed_le continuous_const continuous_re)) (h.closed_bij.mapsTo hz)
  have hne {z : ℂ} (hz : z ∈ closedBall 0 1) : (ε : ℂ) + F z ≠ 0 := by
    intro eq
    have ht := congrArg Complex.re eq
    simp at ht; linarith [hr hz]
  have hzero : (H 0).re = _ := congrArg (fun u : ℂ => (((2*ε : ℝ) : ℂ)/((ε : ℂ)+u)).re) h.zero
  rw [← hzero]
  apply mass_le_re_barrier (H := H) h measurableSet_closedBall
  · exact (differentiableOn_const (((2*ε : ℝ) : ℂ))).div ((differentiableOn_const (ε : ℂ)).add h.holomorphic)
      (fun _ hz => hne (ball_subset_closedBall hz))
  · exact continuousOn_const.div (continuousOn_const.add h.closed_continuous) (fun _ hz => hne hz)
  · intro z hz
    have hclosed := sphere_subset_closedBall hz
    have hpos := Complex.normSq_pos.mpr (hne hclosed)
    have hden : Complex.normSq ((ε : ℂ) + F z) = ε^2 + 2*ε*(F z).re + Complex.normSq (F z) := by
      simp [Complex.normSq_apply, sq]; ring
    have hform : (H z).re = 2*ε*(ε+(F z).re)/Complex.normSq ((ε : ℂ) + F z) := by simp [H, Complex.div_re]
    rw [hform]
    by_cases hin : folding β (F z) ∈ closedBall (β : ℂ) (ε^2)
    · rw [indicator_of_mem hin]
      have hb := mem_closedBall.mp hin
      rw [dist_eq_norm, folding, add_sub_cancel_right, norm_pow, Complex.sq_norm] at hb
      apply (le_div_iff₀ hpos).mpr
      rw [hden]; linarith
    · rw [indicator_of_notMem hin]
      exact div_nonneg (mul_nonneg (by positivity) (add_nonneg he.le (hr hclosed))) hpos.le

/-- Explicit bound for the harmonic measure of the newly added slit segment. -/
theorem mass_added_segment_le {α β : ℝ} {F : ℂ → ℂ} (hab : α < β) (hr : β < 0)
    (h : CenteredUnfoldedChart β F) :
    mass β F {w : ℂ | w.im = 0 ∧ α ≤ w.re ∧ w.re ≤ β} ≤
      2 * Real.sqrt (β-α) / (Real.sqrt (β-α) + Real.sqrt (-β)) := by
  let ε := Real.sqrt (β-α)
  let t := Real.sqrt (-β)
  have he : 0 < ε := Real.sqrt_pos.2 (sub_pos.2 hab)
  have ht : 0 < t := Real.sqrt_pos.2 (neg_pos.2 hr)
  have hes : ε^2 = β-α := Real.sq_sqrt (sub_nonneg.2 hab.le)
  have hts : t^2 = -β := Real.sq_sqrt (neg_nonneg.2 hr.le)
  have hfold : folding β (t : ℂ) = 0 := by
    change (t : ℂ)^2 + (β : ℂ) = 0
    exact_mod_cast (show t^2+β=0 by linarith)
  have hun := unfolding_folding_of_re_pos (α := β) (u := (t : ℂ)) (by simpa using ht)
  rw [hfold] at hun
  apply le_trans (mass_mono (G := closedBall (β : ℂ) (ε^2)) ?_) ?_
  · intro w hw
    obtain ⟨him,hlo,hhi⟩ := hw
    have hwre : (w.re : ℂ) = w := Complex.ext (by simp) (by simpa using him.symm)
    rw [mem_closedBall, dist_eq_norm, ← hwre, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hhi), hes]
    linarith
  · have hb := mass_tip_ball_le he h
    rw [hun, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re] at hb; exact hb

/-- Both banks of every nontrivial added open segment have positive total mass. -/
theorem mass_added_segment_pos {α β : ℝ} {F : ℂ → ℂ} (hl : -1 < α) (hab : α < β)
    (hr : β < 0) (h : CenteredUnfoldedChart β F) :
    0 < mass β F {w : ℂ | w.im = 0 ∧ α < w.re ∧ w.re < β} := by
  let m : ℝ := (α+β)/2
  have hm : α < m ∧ m < β := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let U := radialDomain ∩ Complex.re ⁻¹' Ioo α β
  have hU : IsOpen U := isOpen_radialDomain.inter (isOpen_Ioo.preimage continuous_re)
  have hmb : (m : ℂ) ∈ radialDomain := by
    change ‖(m : ℂ)‖ < radialRadius (m : ℂ); simp [radialRadius, abs_of_neg (hm.2.trans hr)]
    linarith [hm.1]
  have hms : (m : ℂ) ∈ BelgianChocolate.SlitStarConvex.negativeSlit β :=
    ⟨by simp, by simpa using (hl.trans hm.1).le, by simpa using hm.2.le⟩
  have him := h.physical_boundary_image (hl.trans hab) hr
  have hmem : (m : ℂ) ∈ (folding β ∘ F) '' sphere 0 1 := by rw [him]; exact Or.inr hms
  obtain ⟨ζ,hζ,hζm⟩ := hmem
  apply mass_pos_of_isOpen_hit h hU _ hζ
  · change (folding β ∘ F) ζ ∈ U
    rw [hζm]; exact ⟨hmb, hm⟩
  · intro z hz hzu
    have hb : (folding β ∘ F) z ∈ frontier radialDomain ∪ _ := him ▸ mem_image_of_mem _ hz
    rcases hb with hf | hs
    · exact False.elim (hf.2 (isOpen_radialDomain.interior_eq.symm ▸ hzu.1))
    · exact ⟨hs.1, hzu.2⟩

end BelgianChocolate.SlitHarmonicMeasure

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Metric Set MeasureTheory BelgianChocolate.SlitBoundaryGeometry BelgianChocolate.SlitSquareRoot
open BelgianChocolate.SlitStarConvex
open scoped Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
/-- As the slit shrinks at the left endpoint, the rational harmonic
barrier `(1-α²)/(1-αw)` equals or exceeds one along the slit. -/
theorem b_le_one_sub_sq {α : ℝ} {F : ℂ → ℂ} (hl : -1 < α) (hr : α < 0)
    (h : CenteredUnfoldedChart α F) : b α F ≤ 1-α^2 := by
  let G := folding α ∘ F
  let H := fun z : ℂ => ((1-α^2 : ℝ) : ℂ)/(1-(α : ℂ)*G z)
  have hk : 0 < 1-α^2 := by nlinarith [mul_pos (by linarith : 0 < 1+α) (by linarith : 0 < 1-α)]
  have hden {z : ℂ} (hz : z ∈ closedBall 0 1) : 0 < (1-(α : ℂ)*G z).re := by
    have hn : ‖G z‖ ≤ 1 := norm_folded_chart_le_one h hz
    have hlr := (neg_le_of_abs_le ((Complex.abs_re_le_norm (G z)).trans hn))
    simp [Complex.mul_re]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hr.le (by linarith : 0 ≤ (G z).re+1)]
  have hne {z : ℂ} (hz : z ∈ closedBall 0 1) : 1-(α : ℂ)*G z ≠ 0 := by
    intro he
    have hh := hden hz
    rw [he] at hh; simp at hh
  have hdiff := h.folded_interior.2.1
  have hcont : ContinuousOn G (closedBall 0 1) :=
    (differentiable_folding α).continuous.comp_continuousOn h.closed_continuous
  have hH₀ : (H 0).re = 1-α^2 := by
    have hz : G 0 = 0 := h.folded_interior.1
    simp only [H, hz, mul_zero, sub_zero, div_one, ofReal_re]
  rw [← hH₀]
  apply mass_le_re_barrier (H := H) h
  · change MeasurableSet ({w : ℂ | w.im = 0} ∩ ({w : ℂ | -1 ≤ w.re} ∩ {w : ℂ | w.re ≤ α}))
    exact ((isClosed_eq continuous_im continuous_const).inter
      ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const))).measurableSet
  · change DifferentiableOn ℂ (fun z => ((1-α^2 : ℝ) : ℂ)/(1-(α : ℂ)*G z)) _
    have hdG : DifferentiableOn ℂ G (ball 0 1) := hdiff
    exact (differentiableOn_const _).div ((differentiableOn_const (1 : ℂ)).sub
      (hdG.const_mul (α : ℂ))) (fun _ hz => hne (ball_subset_closedBall hz))
  · change ContinuousOn (fun z => ((1-α^2 : ℝ) : ℂ)/(1-(α : ℂ)*G z)) _
    have h1 : ContinuousOn (fun _ : ℂ => (1 : ℂ)) (closedBall 0 1) := continuousOn_const
    have hk' : ContinuousOn (fun _ : ℂ => ((1-α^2 : ℝ) : ℂ)) (closedBall 0 1) := continuousOn_const
    exact hk'.div (h1.sub (hcont.const_mul (α : ℂ))) (fun _ hz => hne hz)
  · intro z hz
    have hz' := sphere_subset_closedBall hz
    by_cases he : G z ∈ negativeSlit α
    · change (negativeSlit α).indicator (fun _ => (1 : ℝ)) (G z) ≤ (H z).re
      rw [Set.indicator_of_mem he]
      have hzr : ((G z).re : ℂ) = G z := Complex.ext (by simp) (by simpa using he.1.symm)
      have hb := he.2.2
      have hp := hden hz'
      rw [← hzr] at hp; simp only [← ofReal_mul, ← ofReal_one, ← ofReal_sub, ofReal_re] at hp
      change 1 ≤ (((1-α^2 : ℝ) : ℂ)/(1-(α : ℂ)*G z)).re
      rw [← hzr]; simp only [← ofReal_mul, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re]
      apply (one_le_div hp).mpr
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hr.le (sub_nonneg.mpr hb)]
    · change (negativeSlit α).indicator (fun _ => (1 : ℝ)) (G z) ≤ (H z).re
      rw [Set.indicator_of_notMem he]
      change 0 ≤ (((1-α^2 : ℝ) : ℂ)/(1-(α : ℂ)*G z)).re
      simp only [Complex.div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
      exact div_nonneg (mul_nonneg hk.le (hden hz').le) (Complex.normSq_nonneg _)

/-- The lower semicircle has mass at most three quarters for every centered
chart. The majorant is the real part of `(3+w²+2iw)/4`. -/
theorem d_le_three_quarters {α : ℝ} {F : ℂ → ℂ} (h : CenteredUnfoldedChart α F) : d α F ≤ 3/4 := by
  let E : Set ℂ := {w | ‖w‖ = 1 ∧ w.im ≤ 0}
  have hsub : lowerEdge ⊆ E := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [Complex.norm_exp, Complex.mul_re]
    · simp [Complex.exp_im]
      exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  apply (mass_mono (α := α) (F := F) hsub).trans
  let G := folding α ∘ F
  let H := fun z : ℂ => (3+(G z)^2+2*I*G z)/4
  have hc : ContinuousOn G (closedBall 0 1) :=
    (differentiable_folding α).continuous.comp_continuousOn h.closed_continuous
  have hd : DifferentiableOn ℂ G (ball 0 1) := h.folded_interior.2.1
  have h0 : (H 0).re = 3/4 := by norm_num [H, G, h.zero]
  rw [← h0]
  apply mass_le_re_barrier (H := H) h
  · change MeasurableSet ({w : ℂ | ‖w‖ = 1} ∩ {w : ℂ | w.im ≤ 0})
    exact ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_im continuous_const)).measurableSet
  · exact (((differentiableOn_const (3 : ℂ)).add (hd.pow 2)).add
      (hd.const_mul (2*I))).div_const 4
  · have hcst : ContinuousOn (fun _ : ℂ => (3 : ℂ)) (closedBall 0 1) := continuousOn_const
    exact ((hcst.add (hc.pow 2)).add (hc.const_mul (2*I))).div_const 4
  · intro z hz
    have hnorm : ‖G z‖ ≤ 1 := norm_folded_chart_le_one h (sphere_subset_closedBall hz)
    have him := (abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm))
    have hform : (H z).re = (3+(G z).re^2-(G z).im^2-2*(G z).im)/4 := by
      simp [H, sq, Complex.mul_re]; ring
    change E.indicator (fun _ => (1 : ℝ)) (G z) ≤ (H z).re
    rw [hform]
    by_cases he : G z ∈ E
    · rw [Set.indicator_of_mem he]
      have hsq := Complex.sq_norm (G z)
      rw [he.1] at hsq; simp [Complex.normSq_apply] at hsq
      have hprod := mul_nonpos_of_nonpos_of_nonneg he.2 (by linarith [him.1] : 0 ≤ 1+(G z).im)
      change (1 : ℝ) ≤ _; nlinarith
    · rw [Set.indicator_of_notMem he]
      have habs := sq_le_sq' him.1 him.2
      nlinarith [sq_nonneg (G z).re]

/-- A concrete short slit already gives the left sign required by the intermediate-value argument. -/
theorem a_gt_b_of_short_slit {α : ℝ} {F : ℂ → ℂ} (hl : -1 < α) (hr : α < 0)
    (hsmall : 7 / 8 < α^2) (h : CenteredUnfoldedChart α F) : b α F < a α F := by
  linarith [b_le_one_sub_sq hl hr h, d_le_three_quarters h, a_add_b_add_d h hl hr]

theorem a_gt_b_at_short_slit {F : ℂ → ℂ} (h : CenteredUnfoldedChart (-19/20) F) :
    b (-19/20) F < a (-19/20) F := by
  exact a_gt_b_of_short_slit (by norm_num) (by norm_num) (by norm_num) h

end BelgianChocolate.SlitHarmonicMeasure

namespace BelgianChocolate.SlitHarmonicMeasure

open Complex Metric Set BelgianChocolate.SlitBoundaryGeometry BelgianChocolate.SlitSquareRoot
open BelgianChocolate.SlitStarConvex
open scoped Topology

private noncomputable def outerRadius : ℝ := Real.exp (-(Real.pi / 2))

private theorem outerRadius_pos : 0 < outerRadius := Real.exp_pos _

private theorem outerRadius_le_one : outerRadius ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])

private theorem curvedEdge_norm_ge {w : ℂ} (hw : w ∈ MarkedRealAxis.curvedEdge) : outerRadius ≤ ‖w‖ := by
  obtain ⟨θ, hθ, rfl⟩ := hw
  exact (norm_upperPoint_bounds ⟨hθ.1.le, hθ.2.le⟩).1

private theorem lowerEdge_norm_ge {w : ℂ} (hw : w ∈ lowerEdge) : outerRadius ≤ ‖w‖ := by
  obtain ⟨θ, _, rfl⟩ := hw
  simpa [Complex.norm_exp, Complex.mul_re] using outerRadius_le_one

/-- The real part of a quadratic on the unfolded chart majorizes the
indicator of the region beyond the minimum radius of the outer arcs. -/
private theorem outer_mass_le {α : ℝ} {F : ℂ → ℂ} (hr : α < 0)
    (hnear : -α ≤ outerRadius / 2) (h : CenteredUnfoldedChart α F) :
    mass α F {w | outerRadius ≤ ‖w‖} ≤ 8 * Real.sqrt (-α) / outerRadius := by
  let E : Set ℂ := {w | outerRadius ≤ ‖w‖}
  let H : ℂ → ℂ := fun z => (2 / (outerRadius : ℂ)) * (4 * F z - F z ^ 2)
  have hcoef : (2 / (outerRadius : ℂ)) = ((2 / outerRadius : ℝ) : ℂ) := by
    push_cast
    rfl
  have hform (z : ℂ) : (H z).re = (2 / outerRadius) * (4 * (F z).re - (F z).re ^ 2 + (F z).im ^ 2) := by
    change ((2 / (outerRadius : ℂ)) * (4 * F z - F z ^ 2)).re = _
    rw [hcoef]; simp [Complex.mul_re, Complex.sub_re, pow_two, outerRadius_pos.ne']
    ring
  have hα : ‖(α : ℂ)‖ = -α := by rw [norm_real, Real.norm_eq_abs, abs_of_neg hr]
  have hsquare (z : ℂ) : ‖F z‖ ^ 2 = ‖folding α (F z) - (α : ℂ)‖ := by
    rw [folding, add_sub_cancel_right, norm_pow]
  have hcoef_nonneg : 0 ≤ 2 / outerRadius := div_nonneg (by norm_num) outerRadius_pos.le
  have hcenter : (H 0).re ≤ 8 * Real.sqrt (-α) / outerRadius := by
    have hzero : folding α (F 0) = 0 := h.folded_interior.1
    have hs0 : ‖F 0‖ ^ 2 = -α := by rw [hsquare, hzero, zero_sub, norm_neg, hα]
    have hn : ‖F 0‖ = Real.sqrt (-α) := by rw [← hs0, Real.sqrt_sq (norm_nonneg _)]
    have hs : (F 0).re ≤ Real.sqrt (-α) := hn ▸ Complex.re_le_norm (F 0)
    rw [hform]
    have hleft : 4 * (F 0).re - (F 0).re ^ 2 + (F 0).im ^ 2 ≤ 4 * Real.sqrt (-α) := by
      have he := congrArg Complex.re (show (F 0)^2 + (α : ℂ) = 0 from hzero)
      simp [pow_two, Complex.mul_re] at he; linarith
    calc
      _ ≤ (2 / outerRadius) * (4 * Real.sqrt (-α)) := mul_le_mul_of_nonneg_left hleft hcoef_nonneg
      _ = _ := by ring
  apply le_trans (mass_le_re_barrier (H := H) h
    ((isClosed_le continuous_const continuous_norm).measurableSet) ?_ ?_ ?_) hcenter
  · exact ((h.holomorphic.const_mul 4).sub (h.holomorphic.pow 2)).const_mul _
  · exact ((h.closed_continuous.const_mul 4).sub (h.closed_continuous.pow 2)).const_mul _
  · intro z hz
    have hclosed := sphere_subset_closedBall hz
    have hre : 0 ≤ (F z).re := closure_minimal (s := unfoldedDomain α) (fun _ hu => hu.1.le)
        (isClosed_le continuous_const continuous_re) (h.closed_bij.mapsTo hclosed)
    have hnorm : ‖F z‖ ^ 2 ≤ 2 := by
      rw [hsquare z]
      have htri := norm_sub_le (folding α (F z)) (α : ℂ)
      rw [hα] at htri; linarith [norm_folded_chart_le_one h hclosed, outerRadius_le_one]
    have hx : (F z).re ≤ 2 := by
      have hxn := Complex.re_le_norm (F z)
      nlinarith [norm_nonneg (F z)]
    have hmajor : ‖F z‖ ^ 2 ≤ 4 * (F z).re - (F z).re ^ 2 + (F z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [mul_nonneg hre (sub_nonneg.mpr hx)]
    rw [hform]
    change E.indicator (fun _ => (1 : ℝ)) (folding α (F z)) ≤ _
    by_cases he : folding α (F z) ∈ E
    · rw [Set.indicator_of_mem he]
      have hlow : outerRadius / 2 ≤ ‖F z‖ ^ 2 := by
        rw [hsquare z]
        have ht := norm_add_le (folding α (F z) - (α : ℂ)) (α : ℂ)
        rw [sub_add_cancel, hα] at ht
        change outerRadius ≤ ‖folding α (F z)‖ at he; linarith
      calc
        1 = (2 / outerRadius) * (outerRadius / 2) := by field_simp [outerRadius_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans hmajor) hcoef_nonneg
    · rw [Set.indicator_of_notMem he]
      exact mul_nonneg hcoef_nonneg ((sq_nonneg ‖F z‖).trans hmajor)

private theorem a_le_right_bound {α : ℝ} {F : ℂ → ℂ} (hr : α < 0)
    (hnear : -α ≤ outerRadius / 2) (h : CenteredUnfoldedChart α F) :
    a α F ≤ 8 * Real.sqrt (-α) / outerRadius :=
  (mass_mono (fun _ hw => curvedEdge_norm_ge hw)).trans (outer_mass_le hr hnear h)

private theorem d_le_right_bound {α : ℝ} {F : ℂ → ℂ} (hr : α < 0)
    (hnear : -α ≤ outerRadius / 2) (h : CenteredUnfoldedChart α F) :
    d α F ≤ 8 * Real.sqrt (-α) / outerRadius :=
  (mass_mono (fun _ hw => lowerEdge_norm_ge hw)).trans (outer_mass_le hr hnear h)

/-- A concrete slit tip sufficiently close to the origin for the opposite
sign in the intermediate-value argument. -/
noncomputable def rightBalanceTip : ℝ := -(Real.exp (-(Real.pi / 2)) / 64) ^ 2

theorem rightBalanceTip_mem : rightBalanceTip ∈ Ioo (-1 : ℝ) 0 := by
  change -1 < -(outerRadius / 64) ^ 2 ∧ -(outerRadius / 64) ^ 2 < 0
  have hp : 0 < outerRadius / 64 := div_pos outerRadius_pos (by norm_num)
  have hq := outerRadius_le_one
  constructor <;> nlinarith [sq_pos_of_pos hp, mul_nonneg hp.le (show 0 ≤ 1 - outerRadius / 64 by linarith)]

theorem a_lt_b_at_right_tip {F : ℂ → ℂ} (h : CenteredUnfoldedChart rightBalanceTip F) :
    a rightBalanceTip F < b rightBalanceTip F := by
  have hp : 0 < outerRadius / 64 := div_pos outerRadius_pos (by norm_num)
  obtain ⟨hl, hr⟩ := rightBalanceTip_mem
  have hnear : -rightBalanceTip ≤ outerRadius / 2 := by
    change -(-(outerRadius / 64) ^ 2) ≤ outerRadius / 2
    nlinarith [outerRadius_le_one,
      mul_nonneg hp.le (show 0 ≤ 1 - outerRadius / 64 by linarith [outerRadius_le_one])]
  have hbound : 8 * Real.sqrt (-rightBalanceTip) / outerRadius = 1 / 8 := by
    change 8 * Real.sqrt (-(-(outerRadius / 64) ^ 2)) / outerRadius = _
    rw [neg_neg, Real.sqrt_sq hp.le]
    field_simp [outerRadius_pos.ne']; norm_num
  have ha := a_le_right_bound hr hnear h
  have hd := d_le_right_bound hr hnear h
  rw [hbound] at ha hd
  linarith [a_add_b_add_d h hl hr]

end BelgianChocolate.SlitHarmonicMeasure
