import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A boundary lower bound across an isolated exceptional point of a disc. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

private theorem norm_le_one_of_locally_bounded_boundary {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hboundary : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d → ‖G z‖ ≤ 1) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
  let S : Set ℂ := {z ∈ ball 0 1 | 1 < ‖G z‖}
  have hS : S ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
  have hcl : closure S ⊆ ball (0 : ℂ) 1 := by
    intro x hx
    have hxle : x ∈ closedBall (0 : ℂ) 1 :=
      closure_minimal (hS.trans ball_subset_closedBall) isClosed_closedBall hx
    by_contra h
    have hxξ : ‖x‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp hxle) (not_lt.mp (fun h' ↦ h (mem_ball_zero_iff.mpr h')))
    obtain ⟨d, hd, hdG⟩ := hboundary x hxξ
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx d hd
    exact (not_lt.mpr (hdG y hy.1 (by rwa [dist_comm]))) hy.2
  have hfrontier : ∀ x ∈ frontier S, ‖G x‖ ≤ 1 := by
    intro x hx
    by_contra! h
    have hxb := hcl (frontier_subset_closure hx)
    have hxcont : ContinuousAt (fun z ↦ ‖G z‖) x :=
      (hG.continuousOn.continuousAt (isOpen_ball.mem_nhds hxb)).norm
    have hneigh : S ∈ 𝓝 x := Filter.inter_mem (isOpen_ball.mem_nhds hxb) (hxcont (lt_mem_nhds h))
    exact hx.2 (mem_interior_iff_mem_nhds.mpr hneigh)
  intro z hz
  by_contra! h
  exact (not_lt.mpr (Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset hS)
      ⟨hG.mono hS, hG.continuousOn.mono hcl⟩
      hfrontier (subset_closure (show z ∈ S from ⟨hz, h⟩)))) h

private theorem norm_le_one_of_one_boundary_exception {G : ℂ → ℂ} {M : ℝ} {ξ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hM₀ : 0 ≤ M) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ M) (hξ : ‖ξ‖ = 1)
    (hboundary : ∀ η : ℂ, ‖η‖ = 1 → η ≠ ξ → ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z η < d → ‖G z‖ ≤ 1) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
  intro z hz
  by_contra! hn
  have hzne : z ≠ ξ := fun h ↦ by
    have := mem_ball_zero_iff.mp hz
    rw [h, hξ] at this; exact (lt_irrefl 1) this
  have hfac : 0 < ‖(z - ξ) / 2‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hzne) (by norm_num))
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (1 / ‖(z - ξ) / 2‖) hn
  let H : ℂ → ℂ := fun w ↦ (w - ξ) / 2 * G w ^ n
  have hH : DifferentiableOn ℂ H (ball 0 1) :=
    ((differentiable_id.sub_const ξ).div_const (2 : ℂ)).differentiableOn.mul (hG.pow n)
  have hnorm (w : ℂ) : ‖H w‖ = (dist w ξ / 2) * ‖G w‖ ^ n := by simp [H, norm_pow, dist_eq_norm]
  have hunit := norm_le_one_of_locally_bounded_boundary hH (fun η hη ↦ by
    by_cases h : η = ξ
    · subst η
      refine ⟨2 / (1 + M ^ n), by positivity, ?_⟩
      intro w hw hd
      rw [hnorm]
      have hp : ‖G w‖ ^ n ≤ M ^ n := pow_le_pow_left₀ (norm_nonneg _) (hM w hw) _
      have hprod : dist w ξ / 2 * (1 + M ^ n) ≤ 1 := by
        have hpos : 0 < 1 + M ^ n := by positivity
        have h' := (lt_div_iff₀ hpos).mp hd
        linarith
      calc
        dist w ξ / 2 * ‖G w‖ ^ n ≤ dist w ξ / 2 * (1 + M ^ n) := by gcongr; linarith
        _ ≤ 1 := hprod
    · obtain ⟨d, hd, hdG⟩ := hboundary η hη h
      refine ⟨d, hd, ?_⟩
      intro w hw hdw
      have hdist : dist w ξ ≤ 2 := by
        rw [dist_eq_norm]
        have hb : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
        linarith [norm_sub_le w ξ]
      rw [hnorm]
      calc
        dist w ξ / 2 * ‖G w‖ ^ n ≤ 1 * 1 := by
          gcongr
          · linarith
          · exact pow_le_one₀ (norm_nonneg _) (hdG w hw hdw)
        _ = 1 := one_mul 1) z hz
  have hp := (div_lt_iff₀ hfac).mp hn'
  exact (not_lt_of_ge (by simpa only [H, norm_mul, norm_pow, mul_comm] using hunit)) hp

private theorem one_sub_re_mul_conj_eq {ξ η : ℂ} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    1 - (conj ξ * η).re = dist η ξ ^ 2 / 2 := by
  have hξsq := Complex.sq_norm ξ
  have hηsq := Complex.sq_norm η
  rw [hξ, one_pow, Complex.normSq_apply] at hξsq
  rw [hη, one_pow, Complex.normSq_apply] at hηsq
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [mul_re, conj_re, conj_im, sub_re, sub_im]; nlinarith

/-- Lower bounds from inside the disc at all nearby boundary points other than
the distinguished point imply an interior lower bound there too. The proof damps
the exponential of the holomorphic function away from the distinguished point.
An analytic factor removes that single exception in the maximum argument. -/
theorem im_lowerBound_near_boundary_of_puncturedArc {W : ℂ → ℂ} {M : ℝ} {ξ : ℂ}
    (hW : DifferentiableOn ℂ W (ball 0 1)) (hM : ∀ z ∈ ball (0 : ℂ) 1, -M ≤ (W z).im) (hξ : ‖ξ‖ = 1)
    (hnear : ∀ ε > 0, ∃ ρ > 0, ∀ η : ℂ, ‖η‖ = 1 → η ≠ ξ → dist η ξ < ρ →
      ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z η < d → -ε ≤ (W z).im) :
    ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d → -ε ≤ (W z).im := by
  intro ε hε
  let a : ℝ := ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨ρ, hρ, hnear'⟩ := hnear a ha
  let C : ℝ := (max M 0 + 1) / (ρ ^ 2 / 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : C * (ρ ^ 2 / 4) = max M 0 + 1 := by
    dsimp [C]
    field_simp
  let P : ℂ → ℂ := fun z ↦ 1 - conj ξ * z
  have hP : Differentiable ℂ P := (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)
  have hPcont : Continuous (fun z ↦ (P z).re) := Complex.continuous_re.comp hP.continuous
  have hPξ : (P ξ).re = 0 := by simpa [P] using one_sub_re_mul_conj_eq hξ hξ
  have hPnonneg (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ (P z).re := by
    simp only [P, sub_re, one_re, sub_nonneg]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_conj, hξ, one_mul]; exact (mem_ball_zero_iff.mp hz).le
  let G : ℂ → ℂ := fun z ↦ Complex.exp (I * W z - ((a : ℂ) + (C : ℂ) * P z))
  have hG : DifferentiableOn ℂ G (ball 0 1) := by
    exact ((hW.const_mul I).sub ((differentiableOn_const _).add (hP.differentiableOn.const_mul _))).cexp
  have hGnorm (z : ℂ) : ‖G z‖ = Real.exp (-(W z).im - (a + C * (P z).re)) := by
    simp [G, Complex.norm_exp, mul_re]
  have hGM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖G z‖ ≤ Real.exp M := by
    rw [hGnorm, Real.exp_le_exp]; nlinarith [hM z hz, mul_nonneg hC.le (hPnonneg z hz)]
  have hnorm := norm_le_one_of_one_boundary_exception hG (Real.exp_nonneg M) hGM hξ (fun η hη hηξ ↦ by
      by_cases h : dist η ξ < ρ
      · obtain ⟨d, hd, hbound⟩ := hnear' η hη hηξ h
        refine ⟨d, hd, ?_⟩
        intro z hz hzd
        rw [hGnorm, ← Real.exp_zero, Real.exp_le_exp]
        nlinarith [hbound z hz hzd, mul_nonneg hC.le (hPnonneg z hz)]
      · have hPη : ρ ^ 2 / 4 < (P η).re := by
          have hdist := not_lt.mp h
          have hsq := pow_le_pow_left₀ hρ.le hdist 2
          have heq : (P η).re = dist η ξ ^ 2 / 2 := by simpa [P] using one_sub_re_mul_conj_eq hξ hη
          rw [heq]; nlinarith [sq_pos_of_pos hρ]
        obtain ⟨d, hd, hdP⟩ := Metric.nhds_basis_ball.eventually_iff.mp
          ((hPcont.continuousAt : ContinuousAt (fun z ↦ (P z).re) η) (lt_mem_nhds hPη))
        refine ⟨d, hd, ?_⟩
        intro z hz hzd
        have hPz : ρ ^ 2 / 4 < (P z).re := hdP (mem_ball.mpr hzd)
        have hp : C * (ρ ^ 2 / 4) ≤ C * (P z).re := mul_le_mul_of_nonneg_left hPz.le hC.le
        rw [hC'] at hp
        rw [hGnorm, ← Real.exp_zero, Real.exp_le_exp]; linarith [hM z hz, le_max_left M 0])
  have hCξ : C * (P ξ).re < a := by simpa [hPξ] using ha
  have hCPcont : ContinuousAt (fun z ↦ C * (P z).re) ξ := (continuous_const.mul hPcont).continuousAt
  obtain ⟨d, hd, hdP⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hCPcont (gt_mem_nhds hCξ))
  refine ⟨d, hd, ?_⟩
  intro z hz hzd
  have h := hnorm z hz
  rw [hGnorm, ← Real.exp_zero, Real.exp_le_exp] at h
  have hPz := hdP (mem_ball.mpr hzd)
  dsimp [a] at *
  linarith

/-- Convert a local lower bound at a unit boundary point to the radial form used
by the disc comparison theorem. -/
theorem radial_im_lowerBound_of_local {W : ℂ → ℂ} {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hlower : ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d → -ε ≤ (W z).im) :
    ∀ ε > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo b 1, -ε ≤ (W (r • ξ)).im := by
  intro ε hε
  obtain ⟨d, hd, hnear⟩ := hlower ε hε
  let b : ℝ := max (1 - d) (1 / 2)
  have hb : b ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _), ?_⟩
    exact max_lt (by linarith) (by norm_num)
  refine ⟨b, hb, ?_⟩
  intro r hr
  have hr₀ := hb.1.trans hr.1
  apply hnear (r • ξ)
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, hξ, mul_one]
    exact hr.2
  · have hdist : dist (r • ξ) ξ = 1 - r := by
      calc
        dist (r • ξ) ξ = ‖(r - 1) • ξ‖ := by rw [dist_eq_norm, sub_smul, one_smul]
        _ = 1 - r := by rw [norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), hξ, mul_one, neg_sub]
    have hr₁ := (le_max_left (1 - d) (1 / 2)).trans_lt hr.1
    rw [hdist]; linarith

end BelgianChocolate.HarmonicComparison

section HarmonicRadialBound

open Complex Metric Set

namespace BelgianChocolate

private theorem norm_cayley_le_one {w : ℂ} {a : ℝ} (hw : 0 ≤ w.re) (ha : 0 < a) :
    ‖(w - (a : ℂ)) / (w + (a : ℂ))‖ ≤ 1 := by
  have hdenRe : 0 < (w + (a : ℂ)).re := by simpa using add_pos_of_nonneg_of_pos hw ha
  have hden : w + (a : ℂ) ≠ 0 := by
    intro he
    simp [he] at hdenRe
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hden), one_mul]
  have hsq : ‖w - (a : ℂ)‖ ^ 2 ≤ ‖w + (a : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im,
      ofReal_re, ofReal_im, sub_zero, add_zero]
    nlinarith [mul_nonneg hw ha.le]
  nlinarith [norm_nonneg (w - (a : ℂ)), norm_nonneg (w + (a : ℂ))]

/-- A holomorphic map into the closed right half-plane with positive real value at zero
satisfies the lower Harnack bound for its real part. -/
theorem harnack_re_of_mapsTo_rightHalfPlane {A : ℂ → ℂ} {a : ℝ} (hA : DifferentiableOn ℂ A (ball 0 1))
    (hpos : ∀ z ∈ ball 0 1, 0 ≤ (A z).re) (hA0 : A 0 = (a : ℂ)) (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 - ‖z‖) / (1 + ‖z‖)) * a ≤ (A z).re := by
  let T : ℂ → ℂ := fun w => (A w - (a : ℂ)) / (A w + (a : ℂ))
  have hden : ∀ w ∈ ball (0 : ℂ) 1, A w + (a : ℂ) ≠ 0 := by
    intro w hw he
    have h : 0 < (A w + (a : ℂ)).re := by simpa using add_pos_of_nonneg_of_pos (hpos w hw) ha
    simp [he] at h
  have hT : DifferentiableOn ℂ T (ball 0 1) := (hA.sub (differentiableOn_const (a : ℂ))).div
      (hA.add (differentiableOn_const (a : ℂ))) hden
  have hTmaps : MapsTo T (ball 0 1) (closedBall 0 1) := by
    intro w hw
    exact mem_closedBall_zero_iff.mpr (norm_cayley_le_one (hpos w hw) ha)
  have hT0 : T 0 = 0 := by simp [T, hA0]
  have hTbound := Complex.norm_le_norm_of_mapsTo_ball hT hTmaps hT0 hz
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
  change ‖(A z - (a : ℂ)) / (A z + (a : ℂ))‖ ≤ ‖z‖ at hTbound
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hden z hz'))] at hTbound
  have hsq : ‖A z - (a : ℂ)‖ ^ 2 ≤ (‖z‖ * ‖A z + (a : ℂ)‖) ^ 2 := by gcongr
  rw [mul_pow] at hsq
  rw [Complex.sq_norm (A z - (a : ℂ)), Complex.sq_norm (A z + (a : ℂ))] at hsq
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, sub_zero, add_zero] at hsq
  let x := (A z).re
  let y := (A z).im
  let r := ‖z‖
  change (x - a) * (x - a) + y * y ≤ r ^ 2 * ((x + a) * (x + a) + y * y) at hsq
  have hr : 0 ≤ r := norm_nonneg _
  have hr' : r ≤ 1 := hz.le
  have hx : 0 ≤ x := hpos z hz'
  have hy : r ^ 2 * (y * y) ≤ y * y := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]
    simpa using mul_le_mul_of_nonneg_right hr2 (mul_self_nonneg y)
  have hsq' : (a - x) ^ 2 ≤ (r * (x + a)) ^ 2 := by nlinarith
  have hlin : a - x ≤ r * (x + a) := by
    by_contra! hlt
    have hnonneg : 0 ≤ r * (x + a) := mul_nonneg hr (add_nonneg hx ha.le)
    have hmul := mul_pos (sub_pos.mpr hlt) (show 0 < (a - x) + r * (x + a) by linarith)
    nlinarith
  change ((1 - r) / (1 + r)) * a ≤ x
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + r)]; linarith

/-- A strict drop from the normalized center to a lower bound for the imaginary
part yields the radial estimate used in the boundary minimum argument. -/
theorem im_sub_lowerBound_ge_harnack {F : ℂ → ℂ} {m : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) (hm : m < 0)
    (hlower : ∀ z ∈ ball 0 1, m ≤ (F z).im) {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 - ‖z‖) / (1 + ‖z‖)) * (-m) ≤ (F z).im - m := by
  let A : ℂ → ℂ := fun z => -I * F z - (m : ℂ)
  have hA : DifferentiableOn ℂ A (ball 0 1) := (hF.const_mul (-I)).sub (differentiableOn_const (m : ℂ))
  have hA0 : A 0 = ((-m : ℝ) : ℂ) := by simp [A, hF0]
  have hARe (w : ℂ) : (A w).re = (F w).im - m := by simp [A, Complex.mul_re]
  have hpos : ∀ w ∈ ball 0 1, 0 ≤ (A w).re := by
    intro w hw
    rw [hARe]; exact sub_nonneg.mpr (hlower w hw)
  simpa only [hARe] using harnack_re_of_mapsTo_rightHalfPlane hA hpos hA0 (neg_pos.mpr hm) hz

end BelgianChocolate

end HarmonicRadialBound

/-! The analytic primitive used in the unit-disc comparison. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology

/-- The normalized primitive of the holomorphic extension of `W(z) / z`. -/
theorem exists_comparisonPrimitive {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (ball 0 1)) (hW0 : W 0 = 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt F (dslope W 0 z) z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z) := by
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hs := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hzero)).2 hW
  obtain ⟨F, hF0, hF⟩ := hs.isExactOn_ball.with_val_at 0 0
  refine ⟨F, hF0, hF, ?_⟩
  intro z hz
  rw [(hF z hz).deriv]
  by_cases hz0 : z = 0
  · simp [hz0, hW0]
  · rw [dslope_of_ne _ hz0, slope_def_field]
    rw [hW0, sub_zero, sub_zero]
    field_simp

/-- Along a ray, the derivative of the imaginary part is the imaginary part of `W` divided by the radius. -/
theorem hasDerivAt_radial_im {F W : ℂ → ℂ} {ξ : ℂ} {r : ℝ} (hr : r ≠ 0) (hF : DifferentiableAt ℂ F (r • ξ))
    (hW : (r • ξ) * deriv F (r • ξ) = W (r • ξ)) :
    HasDerivAt (fun s : ℝ ↦ (F (s • ξ)).im) ((W (r • ξ)).im / r) r := by
  have hscale : HasDerivAt (fun s : ℝ ↦ s • ξ) ξ r := by simpa using (hasDerivAt_id r).smul_const ξ
  have hFR : HasFDerivAt F ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (r • ξ))).restrictScalars ℝ)
      (r • ξ) := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hchain := imCLM.hasFDerivAt.comp_hasDerivAt r (hFR.comp_hasDerivAt r hscale)
  refine hchain.congr_deriv ?_
  have him := congrArg Complex.im hW
  simp only [real_smul, mul_assoc, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him
  apply (eq_div_iff hr).2
  change (ξ * deriv F (r • ξ)).im * r = (W (r • ξ)).im
  rw [mul_comm _ r]; simpa only [real_smul, mul_im] using him

/-- On an interior circle, the angular derivative of the imaginary part is the
real part of the original function `W`. -/
theorem hasDerivAt_angular_im {F W : ℂ → ℂ} {r θ : ℝ} (hF : DifferentiableAt ℂ F (circleMap 0 r θ))
    (hW : circleMap 0 r θ * deriv F (circleMap 0 r θ) = W (circleMap 0 r θ)) :
    HasDerivAt (fun s : ℝ ↦ (F (circleMap 0 r s)).im) (W (circleMap 0 r θ)).re θ := by
  have hFR : HasFDerivAt F
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (circleMap 0 r θ))).restrictScalars ℝ)
      (circleMap 0 r θ) := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hchain := imCLM.hasFDerivAt.comp_hasDerivAt θ (hFR.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ))
  refine hchain.congr_deriv ?_
  change (circleMap 0 r θ * I * deriv F (circleMap 0 r θ)).im = _
  rw [mul_right_comm, hW]; simp

/-- A real radial profile with an inward linear gap at its endpoint cannot have
derivatives bounded from below by arbitrarily small negative constants near that
endpoint. The proof uses only the mean value theorem. -/
theorem not_eventually_deriv_ge_of_radial_gap {d d' : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hcont : ContinuousOn d (Icc 0 1)) (hderiv : ∀ r ∈ Ioo 0 1, HasDerivAt d (d' r) r)
    (hgap : ∀ r ∈ Ioo 0 1, a * (1 - r) ≤ d r - d 1) :
    ¬ (∀ ε > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo b 1, -ε ≤ d' r) := by
  intro h
  obtain ⟨b, hb, hnear⟩ := h (a / 2) (by positivity)
  obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope d d' hb.2 (hcont.mono (Icc_subset_Icc_left hb.1.le))
    (fun x hx ↦ hderiv x ⟨hb.1.trans hx.1, hx.2⟩)
  have hden : 0 < 1 - b := sub_pos.mpr hb.2
  have huv := (le_div_iff₀ hden).1 (heq ▸ hnear r hr)
  nlinarith [hgap b hb, mul_pos ha hden]

/-- Unit-disc comparison after the boundary data have been expressed radially:
at each boundary minimum of the imaginary part of the primitive, the radial
imaginary difference has lower limit at least zero. -/
theorem eqOn_zero_of_radialBoundaryComparison {F W : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hF0 : F 0 = 0) (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z)
    (hcont : ContinuousOn (fun z ↦ (F z).im) (closedBall 0 1)) (hboundary : ∀ ξ : ℂ, ‖ξ‖ = 1 →
      IsMinOn (fun z ↦ (F z).im) (closedBall 0 1) ξ →
      ∀ ε > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo b 1, -ε ≤ (W (r • ξ)).im) :
    EqOn W (fun _ ↦ 0) (ball 0 1) := by
  let D : ℂ → ℝ := fun z ↦ (F z).im
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hclosedzero : (0 : ℂ) ∈ closedBall 0 1 := ball_subset_closedBall hzero
  obtain ⟨ξ, hξ, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0, hclosedzero⟩ hcont
  have hconst_of_inner_min (c : ℂ) (hc : c ∈ ball 0 1)
      (hmc : IsMinOn D (ball 0 1) c) : EqOn W (fun _ ↦ 0) (ball 0 1) := by
    let G : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * F z)
    have hG : DifferentiableOn ℂ G (ball 0 1) := (hF.const_mul Complex.I).cexp
    have hGnorm (z : ℂ) : ‖G z‖ = Real.exp (-D z) := by
      rw [Complex.norm_exp]
      congr 1
      simp [D, Complex.mul_re]
    have hGmax : IsMaxOn (norm ∘ G) (ball 0 1) c := by
      intro z hz
      change ‖G z‖ ≤ ‖G c‖
      rw [hGnorm, hGnorm, Real.exp_le_exp]; exact neg_le_neg (hmc hz)
    have hGc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hG hc hGmax
    intro z hz
    have hdF := (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := (hdF.const_mul Complex.I).cexp
    have hdeq : G =ᶠ[nhds z] (fun _ ↦ G c) := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hGc
    have hdz := hd.unique ((hasDerivAt_const z (G c)).congr_of_eventuallyEq hdeq)
    change G z * (Complex.I * deriv F z) = 0 at hdz
    have hdz' := (mul_eq_zero.mp hdz).resolve_left (Complex.exp_ne_zero _)
    have hdz'' := (mul_eq_zero.mp hdz').resolve_left Complex.I_ne_zero
    simpa [hdz''] using (hW z hz).symm
  by_cases hinner : ξ ∈ ball (0 : ℂ) 1
  · exact hconst_of_inner_min ξ hinner (fun z hz ↦ hmin (ball_subset_closedBall hz))
  have hξnorm : ‖ξ‖ = 1 := by
    rw [mem_closedBall_zero_iff] at hξ
    rw [mem_ball_zero_iff, not_lt] at hinner; exact le_antisymm hξ hinner
  have hmle : D ξ ≤ 0 := by simpa [D, hF0] using hmin hclosedzero
  by_cases hm : D ξ = 0
  · apply hconst_of_inner_min 0 hzero
    intro z hz
    have hz' := hmin (ball_subset_closedBall hz)
    change D ξ ≤ D z at hz'; simpa [D, hF0, hm] using (show 0 ≤ D z by linarith)
  have hmneg : D ξ < 0 := lt_of_le_of_ne hmle hm
  let a : ℝ := -D ξ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • ξ‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hξnorm, mul_one]
  have hmem (r : ℝ) (hr : r ∈ Ioo 0 1) : r • ξ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm _ hr.1.le]; exact hr.2
  let d : ℝ → ℝ := fun r ↦ D (r • ξ)
  have hdcont : ContinuousOn d (Icc 0 1) := by
    apply hcont.comp (continuous_id.smul continuous_const).continuousOn
    intro r hr
    change r • ξ ∈ closedBall (0 : ℂ) 1
    rw [mem_closedBall_zero_iff, hnorm _ hr.1]; exact hr.2
  have hdderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt d ((W (r • ξ)).im / r) r := by
    intro r hr
    exact hasDerivAt_radial_im hr.1.ne'
      (hF.differentiableAt (isOpen_ball.mem_nhds (hmem r hr))) (hW _ (hmem r hr))
  have hgap (r : ℝ) (hr : r ∈ Ioo 0 1) : a * (1 - r) ≤ d r - d 1 := by
    have hbound := BelgianChocolate.im_sub_lowerBound_ge_harnack hF hF0 hmneg
      (fun z hz ↦ hmin (ball_subset_closedBall hz)) (mem_ball_zero_iff.mp (hmem r hr))
    rw [hnorm _ hr.1.le] at hbound
    have hstep : a ≤ (-D ξ) / (1 + r) := by
      apply (le_div_iff₀ (by linarith [hr.1] : 0 < 1 + r)).2
      have ht := mul_nonneg ha.le (sub_nonneg.mpr hr.2.le)
      dsimp [a] at *
      nlinarith
    calc
      a * (1 - r) ≤ ((-D ξ) / (1 + r)) * (1 - r) := mul_le_mul_of_nonneg_right hstep (by linarith [hr.2])
      _ = (1 - r) / (1 + r) * (-D ξ) := by ring
      _ ≤ d r - d 1 := by simpa [d] using hbound
  exfalso
  apply not_eventually_deriv_ge_of_radial_gap ha hdcont hdderiv hgap
  intro ε hε
  obtain ⟨b, hb, hnear⟩ := hboundary ξ hξnorm hmin (ε / 2) (by positivity)
  refine ⟨max b (1 / 2), ⟨lt_of_lt_of_le hb.1 (le_max_left _ _), ?_⟩, ?_⟩
  · exact max_lt hb.2 (by norm_num)
  · intro r hr
    have hbr := (le_max_left b (1 / 2)).trans_lt hr.1
    have hhalf := (le_max_right b (1 / 2)).trans_lt hr.1
    rw [le_div_iff₀ (by linarith : 0 < r)]
    nlinarith [hnear r ⟨hbr, hr.2⟩, mul_pos hε (sub_pos.mpr hhalf)]

end BelgianChocolate.HarmonicComparison

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology

private theorem contracted_mem {z : ℂ} (hz : z ∈ closedBall 0 1) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) : r • z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact (mul_le_of_le_one_right hr (mem_closedBall_zero_iff.mp hz)).trans_lt hr'

/-- Radial increments of the imaginary primitive are uniformly Lipschitz
on the outer half of each radius, including radii ending at the unit circle. -/
theorem radial_im_dist_le {F W : ℂ → ℂ} {M : ℝ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z) (hM : ∀ z ∈ ball (0 : ℂ) 1, |(W z).im| ≤ M)
    {z : ℂ} (hz : z ∈ closedBall 0 1) {r s : ℝ} (hr : r ∈ Ico (1/2 : ℝ) 1) (hs : s ∈ Ico (1/2 : ℝ) 1) :
    dist (F (r • z)).im (F (s • z)).im ≤ (2*M) * dist r s := by
  let d : ℝ → ℝ := fun t ↦ (F (t • z)).im
  let d' : ℝ → ℝ := fun t ↦ (W (t • z)).im / t
  have hmem (t : ℝ) (ht : t ∈ Ico (1/2 : ℝ) 1) : t • z ∈ ball (0 : ℂ) 1 :=
    contracted_mem hz (by linarith [ht.1]) ht.2
  have hder (t : ℝ) (ht : t ∈ Ico (1/2 : ℝ) 1) : HasDerivAt d (d' t) t :=
    hasDerivAt_radial_im (by linarith [ht.1])
      (hF.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))) (hW _ (hmem t ht))
  have hbound (t : ℝ) (ht : t ∈ Ico (1/2 : ℝ) 1) : ‖d' t‖ ≤ 2*M := by
    have hpos : 0 < t := by linarith [ht.1]
    have hb := hM _ (hmem t ht)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hb
    rw [Real.norm_eq_abs, show d' t = _ from rfl, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr ht.1)]
  simpa only [dist_eq_norm] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hder t ht).hasDerivWithinAt) hbound (convex_Ico _ _) hs hr)

/-- The imaginary part of the primitive has a continuous closed-disc trace
when the imaginary part of `z * deriv F z` is bounded. -/
theorem exists_continuousOn_im_extension {F W : ℂ → ℂ} {M : ℝ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z) (hM : ∀ z ∈ ball (0 : ℂ) 1, |(W z).im| ≤ M) :
    ∃ D : ℂ → ℝ, ContinuousOn D (closedBall 0 1) ∧ EqOn D (fun z ↦ (F z).im) (ball 0 1) := by
  let r : ℕ → ℝ := fun n ↦ 1 - (1/2 : ℝ) ^ (n+1)
  have hr (n : ℕ) : r n ∈ Ico (1/2 : ℝ) 1 := by
    have hp : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp' : 0 < (1/2 : ℝ)^n := by positivity
    dsimp [r]
    rw [pow_succ]
    constructor <;> linarith
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)
    simpa [r, pow_succ] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.mul (tendsto_const_nhds (x := (1/2 : ℝ))))
  let A : ℕ → ℂ → ℝ := fun n z ↦ (F (r n • z)).im
  have hAc (n : ℕ) : ContinuousOn (A n) (closedBall 0 1) := by
    have hc : Continuous (fun z : ℂ ↦ r n • z) := continuous_id.const_smul (r n)
    have hm : MapsTo (fun z : ℂ ↦ r n • z) (closedBall 0 1) (ball 0 1) :=
      fun z hz ↦ contracted_mem hz (by linarith [(hr n).1]) (hr n).2
    exact Complex.continuous_im.comp_continuousOn (hF.continuousOn.comp hc.continuousOn hm)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self zero_lt_one))
  have hAu : UniformCauchySeqOn A atTop (closedBall 0 1) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have hden : 0 < 2*M+1 := by linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrlim.cauchySeq (ε/(2*M+1)) (div_pos hε hden)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hb := radial_im_dist_le hF hW hM hz (hr m) (hr n)
    have hd := (lt_div_iff₀ hden).mp (hN m hm n hn)
    exact hb.trans_lt (by nlinarith [dist_nonneg (x := r m) (y := r n)])
  let D : ℂ → ℝ := fun z ↦ limUnder atTop (fun n ↦ A n z)
  have hD (z : ℂ) (hz : z ∈ closedBall 0 1) : Tendsto (fun n ↦ A n z) atTop (𝓝 (D z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hAu.cauchySeq hz))
  refine ⟨D, (hAu.tendstoUniformlyOn_of_tendsto hD).continuousOn (Eventually.of_forall hAc).frequently, ?_⟩
  intro z hz
  have hzlim : Tendsto (fun n ↦ r n • z) atTop (𝓝 z) := by simpa using hrlim.smul_const z
  exact tendsto_nhds_unique (hD z (ball_subset_closedBall hz)) (Complex.continuous_im.continuousAt.tendsto.comp
      ((hF.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto.comp hzlim))

/-- A continuous real trace can be supplied independently of the arbitrary
values chosen for the complex primitive outside its domain of holomorphy. -/
theorem eqOn_zero_of_traceBoundaryComparison {F W : ℂ → ℂ} {D : ℂ → ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z)
    (hD : ContinuousOn D (closedBall 0 1)) (hDF : EqOn D (fun z ↦ (F z).im) (ball 0 1))
    (hb : ∀ ξ : ℂ, ‖ξ‖ = 1 → IsMinOn D (closedBall 0 1) ξ →
      ∀ ε > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo b 1, -ε ≤ (W (r • ξ)).im) :
    EqOn W (fun _ ↦ 0) (ball 0 1) := by
  let G : ℂ → ℂ := fun z ↦ ⟨(F z).re, D z⟩
  have hGF : EqOn G F (ball 0 1) := fun z hz ↦ Complex.ext rfl (hDF hz)
  have hG : DifferentiableOn ℂ G (ball 0 1) := hF.congr hGF
  apply eqOn_zero_of_radialBoundaryComparison hG ((hGF (mem_ball_self zero_lt_one)).trans hF0) _ hD hb
  intro z hz
  have he : G =ᶠ[𝓝 z] F := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hGF
  rw [he.deriv_eq]; exact hW z hz

/-- It suffices to check boundary comparisons on a continuous trace of the
normalized primitive. Boundedness of the imaginary part constructs that trace. -/
theorem eqOn_zero_of_boundedIm_boundaryComparison {W : ℂ → ℂ} {M : ℝ}
    (hW : DifferentiableOn ℂ W (ball 0 1)) (hW0 : W 0 = 0) (hM : ∀ z ∈ ball (0 : ℂ) 1, |(W z).im| ≤ M)
    (hb : ∀ (F : ℂ → ℂ) (D : ℂ → ℝ), F 0 = 0 → (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt F (dslope W 0 z) z) →
      (∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z) →
      ContinuousOn D (closedBall 0 1) → EqOn D (fun z ↦ (F z).im) (ball 0 1) →
      ∀ ξ : ℂ, ‖ξ‖ = 1 → IsMinOn D (closedBall 0 1) ξ →
        ∀ ε > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo b 1, -ε ≤ (W (r • ξ)).im) :
    EqOn W (fun _ ↦ 0) (ball 0 1) := by
  obtain ⟨F, hF0, hdF, hFW⟩ := exists_comparisonPrimitive hW hW0
  have hF : DifferentiableOn ℂ F (ball 0 1) := fun z hz ↦ (hdF z hz).differentiableAt.differentiableWithinAt
  obtain ⟨D, hD, hDF⟩ := exists_continuousOn_im_extension hF hFW hM
  exact eqOn_zero_of_traceBoundaryComparison hF hF0 hFW hD hDF (hb F D hF0 hdF hFW hD hDF)

/-- At a point of one-sided continuity of the real part of W, the angular
derivative of the primitive trace equals that real part. -/
theorem hasDerivAt_angular_trace {F W : ℂ → ℂ} {D : ℂ → ℝ} {θ : ℝ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z) (hD : ContinuousOn D (closedBall 0 1))
    (hDF : EqOn D (fun z ↦ (F z).im) (ball 0 1))
    (hcW : ContinuousWithinAt (fun z ↦ (W z).re) (closedBall 0 1) (circleMap 0 1 θ)) :
    HasDerivAt (fun t ↦ D (circleMap 0 1 t)) (W (circleMap 0 1 θ)).re θ := by
  let p := 𝓝[<] (1 : ℝ)
  have hp : Tendsto id p (𝓝 (1 : ℝ)) := nhdsWithin_le_nhds
  have hrad : ∀ᶠ r : ℝ in p, r ∈ Ioo 0 1 := by
    filter_upwards [hp.eventually_const_lt (by norm_num : (0:ℝ) < 1),
      self_mem_nhdsWithin (s := Iio (1 : ℝ))] with r h₀ h₁
    exact ⟨h₀,h₁⟩
  have hinner (r : ℝ) (hr : r ∈ Ioo 0 1) (t : ℝ) : circleMap 0 r t ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, abs_of_pos hr.1] using hr.2
  have hpolar : Continuous (fun q : ℝ × ℝ ↦ circleMap 0 q.1 q.2) := by
    unfold circleMap; fun_prop
  have hcircle (t : ℝ) : ContinuousAt (circleMap 0 1) t := (hasDerivAt_circleMap 0 1 t).continuousAt
  have hjoin : Tendsto (fun q : ℝ × ℝ ↦ circleMap 0 q.1 q.2)
      (p ×ˢ 𝓝 θ) (𝓝[closedBall 0 1] (circleMap 0 1 θ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply (hpolar.continuousAt (x := ((1 : ℝ), θ))).tendsto.mono_left
      rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
    · filter_upwards [tendsto_fst.eventually hrad] with q hq
      exact ball_subset_closedBall (hinner _ hq _)
  have hboundary : Tendsto (circleMap 0 1) (𝓝 θ) (𝓝[closedBall 0 1] (circleMap 0 1 θ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hcircle θ).tendsto, Eventually.of_forall
      (circleMap_mem_closedBall 0 (by norm_num : (0:ℝ) ≤ 1))⟩
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := fun r t : ℝ ↦ (F (circleMap 0 r t)).im)
    (f' := fun r t : ℝ ↦ (W (circleMap 0 r t)).re) (g' := fun t : ℝ ↦ (W (circleMap 0 1 t)).re) (l := p)
  · exact tendstoUniformlyOnFilter_iff_tendsto.mpr
      (((hcW.tendsto.comp (hboundary.comp tendsto_snd)).prodMk_nhds (hcW.tendsto.comp hjoin)).mono_right
        (nhds_le_uniformity _))
  · filter_upwards [tendsto_fst.eventually hrad] with q hq
    exact hasDerivAt_angular_im (hF.differentiableAt (isOpen_ball.mem_nhds (hinner _ hq _)))
      (hW _ (hinner _ hq _))
  · apply Eventually.of_forall
    intro t
    have hb := circleMap_mem_closedBall (0 : ℂ) (by norm_num : (0:ℝ) ≤ 1) t
    have ht : Tendsto (fun r : ℝ ↦ circleMap 0 r t) p (𝓝[closedBall 0 1] (circleMap 0 1 t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Continuous (fun r : ℝ ↦ circleMap 0 r t) :=
          by unfold circleMap; fun_prop
        exact (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hrad] with r hr using ball_subset_closedBall (hinner _ hr _)
    have hDt : Tendsto (fun r : ℝ ↦ D (circleMap 0 r t)) p (𝓝 (D (circleMap 0 1 t))) :=
      (hD _ hb).tendsto.comp ht
    apply hDt.congr'
    filter_upwards [hrad] with r hr using hDF (hinner _ hr _)

/-- At a minimum on a graph arc the angular derivative vanishes, so the
boundary real parts of the compared functions agree. -/
theorem re_eq_zero_of_trace_isMinOn {F W : ℂ → ℂ} {D : ℂ → ℝ} {θ : ℝ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W z)
    (hD : ContinuousOn D (closedBall 0 1)) (hDF : EqOn D (fun z ↦ (F z).im) (ball 0 1))
    (hcW : ContinuousWithinAt (fun z ↦ (W z).re) (closedBall 0 1) (circleMap 0 1 θ))
    (hm : IsMinOn D (closedBall 0 1) (circleMap 0 1 θ)) :
    (W (circleMap 0 1 θ)).re = 0 := by
  have hmin : IsLocalMin (fun t ↦ D (circleMap 0 1 t)) θ :=
    Eventually.of_forall fun t ↦ hm (circleMap_mem_closedBall _ (by norm_num) t)
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_angular_trace hF hW hD hDF hcW)

/-- A same-graph boundary point at a minimum has zero imaginary difference.
Only relative continuity at that point and the two graph identities are used. -/
theorem im_eq_zero_of_sameGraph_min {F W₁ W₀ : ℂ → ℂ} {D : ℂ → ℝ} {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hF : DifferentiableOn ℂ F (ball 0 1))
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W₁ z - W₀ z)
    (hD : ContinuousOn D (closedBall 0 1)) (hDF : EqOn D (fun z ↦ (F z).im) (ball 0 1))
    (hc₁ : ContinuousWithinAt W₁ (closedBall 0 1) ξ) (hc₀ : ContinuousWithinAt W₀ (closedBall 0 1) ξ)
    (hm : IsMinOn D (closedBall 0 1) ξ) {v : ℝ → ℝ}
    (h₁ : (W₁ ξ).im = v (W₁ ξ).re) (h₀ : (W₀ ξ).im = v (W₀ ξ).re) :
    (W₁ ξ - W₀ ξ).im = 0 := by
  have hξarg : circleMap 0 1 ξ.arg = ξ := by
    simpa only [circleMap_zero, ← hξ] using Complex.norm_mul_exp_arg_mul_I ξ
  have hc : ContinuousWithinAt (fun z ↦ (W₁ z - W₀ z).re) (closedBall 0 1) ξ :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt (hc₁.sub hc₀)
  have he := re_eq_zero_of_trace_isMinOn (θ := ξ.arg) hF hW hD hDF (by simpa only [hξarg] using hc) (by simpa only [hξarg] using hm)
  rw [hξarg, Complex.sub_re, sub_eq_zero] at he
  rw [Complex.sub_im, h₁, h₀, he, sub_self]

/-- At a minimum on a common boundary graph, the interior imaginary difference
obeys the lower bound in the radial comparison. -/
theorem graph_arc_radial_lowerBound {F W₁ W₀ : ℂ → ℂ} {D : ℂ → ℝ} {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hF : DifferentiableOn ℂ F (ball 0 1))
    (hW : ∀ z ∈ ball (0 : ℂ) 1, z * deriv F z = W₁ z - W₀ z)
    (hD : ContinuousOn D (closedBall 0 1)) (hDF : EqOn D (fun z ↦ (F z).im) (ball 0 1))
    (hc₁ : ContinuousWithinAt W₁ (closedBall 0 1) ξ) (hc₀ : ContinuousWithinAt W₀ (closedBall 0 1) ξ)
    (hm : IsMinOn D (closedBall 0 1) ξ) {v : ℝ → ℝ}
    (h₁ : (W₁ ξ).im = v (W₁ ξ).re) (h₀ : (W₀ ξ).im = v (W₀ ξ).re) :
    ∀ ε > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo b 1, -ε ≤ (W₁ (r • ξ) - W₀ (r • ξ)).im := by
  have hi := im_eq_zero_of_sameGraph_min hξ hF hW hD hDF hc₁ hc₀ hm h₁ h₀
  have hc : ContinuousWithinAt (fun z ↦ (W₁ z - W₀ z).im) (closedBall 0 1) ξ :=
    Complex.continuous_im.continuousAt.comp_continuousWithinAt (hc₁.sub hc₀)
  intro ε hε
  have hnear := Metric.continuousWithinAt_iff.mp hc ε hε
  obtain ⟨δ, hδ, hclose⟩ := hnear
  refine ⟨max (1/2) (1-δ/2), ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, ?_⟩
  intro r hr
  have hr₀ : 0 ≤ r := by linarith [(le_max_left (1/2:ℝ) (1-δ/2)).trans_lt hr.1]
  have hrδ := (le_max_right (1/2:ℝ) (1-δ/2)).trans_lt hr.1
  have hrmem : r • ξ ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀,
      hξ, mul_one] using hr.2.le
  have hrdist : dist (r • ξ) ξ < δ := by
    rw [dist_eq_norm, show r • ξ - ξ = (r - 1) • ξ by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, hξ, mul_one,
      abs_of_nonpos (by linarith [hr.2] : r - 1 ≤ 0)]
    linarith
  have hl := hclose hrmem hrdist
  change dist (W₁ (r • ξ) - W₀ (r • ξ)).im (W₁ ξ - W₀ ξ).im < ε at hl
  rw [hi, Real.dist_eq, sub_zero, abs_lt] at hl; exact hl.1.le

end BelgianChocolate.HarmonicComparison

/-! The boundary estimates for the harmonic comparison of two holomorphic maps. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology

/-- The three seams of the disc comparison are instances of this estimate. On
the graph arc the competing trace is nonnegative, and the candidate's trace
approaches zero. On the remaining open arcs the interior lower bound is already
available. The seam itself needs no boundary value of either function. -/
theorem im_lowerBound_near_seam {W₀ W₁ : ℂ → ℂ} {G E : Set ℂ} {M : ℝ} {ξ : ℂ}
    (hW : DifferentiableOn ℂ (fun z ↦ W₁ z - W₀ z) (ball 0 1))
    (hM : ∀ z ∈ ball (0 : ℂ) 1, -M ≤ (W₁ z - W₀ z).im) (hξ : ‖ξ‖ = 1) (hE : E.Finite)
    (hGraph : ∀ η ∈ G, ‖η‖ = 1 → η ∉ E →
      ContinuousWithinAt W₁ (closedBall 0 1) η ∧ ContinuousWithinAt W₀ (closedBall 0 1) η ∧ 0 ≤ (W₁ η).im)
    (hOther : ∀ η : ℂ, ‖η‖ = 1 → η ∉ G → η ∉ E →
      ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z η < d → -ε ≤ (W₁ z - W₀ z).im)
    (hTrace : Tendsto (fun z ↦ (W₀ z).im) (𝓝[G] ξ) (𝓝 0)) :
    ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d → -ε ≤ (W₁ z - W₀ z).im := by
  apply im_lowerBound_near_boundary_of_puncturedArc hW hM hξ
  intro ε hε
  have hEopen : IsOpen ((E \ {ξ})ᶜ) := hE.sdiff.isClosed.isOpen_compl
  have hEnhds : (E \ {ξ})ᶜ ∈ 𝓝 ξ := hEopen.mem_nhds (by simp)
  obtain ⟨r, hr, hrE⟩ := Metric.nhds_basis_ball.mem_iff.mp hEnhds
  have hCandidate : ∀ᶠ z in 𝓝[G] ξ, (W₀ z).im < ε := hTrace.eventually (gt_mem_nhds hε)
  obtain ⟨d, hd, hdGraph⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hCandidate
  refine ⟨min r d, lt_min hr hd, ?_⟩
  intro η hη hηξ hdist
  have hηE : η ∉ E := fun h ↦
    (hrE (mem_ball.mpr (hdist.trans_le (min_le_left _ _)))) ⟨h, hηξ⟩
  by_cases hηG : η ∈ G
  · obtain ⟨hW₁, hW₀, hpos⟩ := hGraph η hηG hη hηE
    have hsmall := hdGraph ⟨mem_ball.mpr (hdist.trans_le (min_le_right _ _)), hηG⟩
    have hηlower : -ε < (W₁ η - W₀ η).im := by
      rw [Complex.sub_im]; linarith
    have hCont : ContinuousWithinAt (fun z ↦ (W₁ z - W₀ z).im) (closedBall 0 1) η :=
      Complex.continuous_im.continuousAt.comp_continuousWithinAt (hW₁.sub hW₀)
    have hLoc : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] η, -ε < (W₁ z - W₀ z).im :=
      hCont.eventually (lt_mem_nhds hηlower)
    obtain ⟨s, hs, hsLower⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hLoc
    exact ⟨s, hs, fun z hz hdist ↦
      (hsLower ⟨mem_ball.mpr hdist, ball_subset_closedBall hz⟩).le⟩
  · exact hOther η hη hηG hηE ε hε

/-- Disc comparison with a common graph arc and finitely many seams. The
normalized primitive and its continuous trace are constructed in the proof. -/
theorem eqOn_of_graph_and_boundary_lowerBounds {W₀ W₁ : ℂ → ℂ} {G E : Set ℂ} {g : ℝ → ℝ} {M : ℝ}
    (hW₀ : DifferentiableOn ℂ W₀ (ball 0 1)) (hW₁ : DifferentiableOn ℂ W₁ (ball 0 1))
    (h₀ : W₀ 0 = 0) (h₁ : W₁ 0 = 0) (hM : ∀ z ∈ ball (0 : ℂ) 1, |(W₁ z - W₀ z).im| ≤ M) (hE : E.Finite)
    (hGraph : ∀ ξ ∈ G, ‖ξ‖ = 1 → ξ ∉ E →
      ContinuousWithinAt W₁ (closedBall 0 1) ξ ∧ ContinuousWithinAt W₀ (closedBall 0 1) ξ ∧
      (W₁ ξ).im = g (W₁ ξ).re ∧ (W₀ ξ).im = g (W₀ ξ).re ∧ 0 ≤ (W₁ ξ).im)
    (hOther : ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ ∉ G → ξ ∉ E →
      ∀ ε > 0, ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < d → -ε ≤ (W₁ z - W₀ z).im)
    (hTrace : ∀ ξ ∈ E, ‖ξ‖ = 1 → Tendsto (fun z ↦ (W₀ z).im) (𝓝[G] ξ) (𝓝 0)) :
    EqOn W₁ W₀ (ball 0 1) := by
  have hW : DifferentiableOn ℂ (fun z ↦ W₁ z - W₀ z) (ball 0 1) := hW₁.sub hW₀
  have hW0 : W₁ 0 - W₀ 0 = 0 := by rw [h₁, h₀, sub_zero]
  have heq := eqOn_zero_of_boundedIm_boundaryComparison hW hW0 hM (by
    intro F D _ hdF hFW hD hDF ξ hξ hmin
    by_cases hξE : ξ ∈ E
    · apply radial_im_lowerBound_of_local (W := fun z ↦ W₁ z - W₀ z) hξ
      apply im_lowerBound_near_seam hW (fun z hz ↦ (abs_le.mp (hM z hz)).1) hξ hE
      · intro η hηG hη hηE
        obtain ⟨hc₁, hc₀, _, _, hp⟩ := hGraph η hηG hη hηE
        exact ⟨hc₁, hc₀, hp⟩
      · exact hOther
      · exact hTrace ξ hξE hξ
    · by_cases hξG : ξ ∈ G
      · obtain ⟨hc₁, hc₀, hg₁, hg₀, _⟩ := hGraph ξ hξG hξ hξE
        have hF : DifferentiableOn ℂ F (ball 0 1) :=
          fun z hz ↦ (hdF z hz).differentiableAt.differentiableWithinAt
        exact graph_arc_radial_lowerBound hξ hF hFW hD hDF hc₁ hc₀ hmin hg₁ hg₀
      · exact radial_im_lowerBound_of_local hξ (hOther ξ hξ hξG hξE))
  exact fun z hz ↦ sub_eq_zero.mp (heq hz)

end BelgianChocolate.HarmonicComparison
