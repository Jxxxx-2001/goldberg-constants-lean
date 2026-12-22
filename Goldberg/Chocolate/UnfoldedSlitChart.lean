import Goldberg.Chocolate.SlitRadialDomain
import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach

namespace BelgianChocolate.SlitSquareRoot
open Complex Filter Topology

noncomputable def upperSqrt (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) + (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * I
noncomputable def lowerSqrt (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) - (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * I

theorem continuous_upperSqrt : Continuous upperSqrt := by unfold upperSqrt; fun_prop
theorem continuous_lowerSqrt : Continuous lowerSqrt := by unfold lowerSqrt; fun_prop

theorem sqrt_eq_upperSqrt {z : ℂ} (h : 0 ≤ z.im) : Complex.sqrt z = upperSqrt z := by
  rw [Complex.sqrt_eq_real_add_ite]; simp [upperSqrt, h]

theorem sqrt_eq_lowerSqrt {z : ℂ} (h : z.im < 0) : Complex.sqrt z = lowerSqrt z := by
  rw [Complex.sqrt_eq_real_add_ite]; simp [lowerSqrt, not_le.mpr h, sub_eq_add_neg]

theorem upperSqrt_negative {a : ℝ} (ha : 0 ≤ a) : upperSqrt (-(a : ℂ)) = (Real.sqrt a : ℂ) * I := by
  have hn : ‖(-(a : ℂ))‖ = a := by simp [abs_of_nonneg ha]
  simp only [upperSqrt, hn, neg_re, ofReal_re]
  rw [show (a + -a) / 2 = 0 by ring, show (a - -a) / 2 = a by ring]
  simp

theorem lowerSqrt_negative {a : ℝ} (ha : 0 ≤ a) : lowerSqrt (-(a : ℂ)) = -(Real.sqrt a : ℂ) * I := by
  have hn : ‖(-(a : ℂ))‖ = a := by simp [abs_of_nonneg ha]
  simp only [lowerSqrt, hn, neg_re, ofReal_re]
  rw [show (a + -a) / 2 = 0 by ring, show (a - -a) / 2 = a by ring]
  simp

end BelgianChocolate.SlitSquareRoot

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Filter Topology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot

theorem upperArc_im_nonneg (u : I) : 0 ≤ (upperArc u).im := by
  have hs : 0 ≤ Real.sin (Real.pi * (u : ℝ)) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le u.property.1) (by nlinarith [u.property.2, Real.pi_pos])
  change 0 ≤ (upperPoint (Real.pi * (u : ℝ))).im
  simpa [upperPoint, Complex.mul_im, Complex.exp_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sin] using
    mul_nonneg (Real.exp_pos (-Real.sqrt ((Real.pi * (u : ℝ)) * (Real.pi - Real.pi * (u : ℝ))))).le hs

theorem lowerArc_im_neg {u : I} (hu : u ∈ Ioo (0 : I) 1) : (lowerArc u).im < 0 := by
  have h0 : 0 < (u : ℝ) := hu.1
  have h1 : (u : ℝ) < 1 := hu.2
  have hs : 0 < Real.sin (Real.pi * (u : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  simpa [lowerArc, Complex.exp_mul_I, Real.sin_neg, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_sin] using neg_lt_zero.mpr hs

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Topology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot

noncomputable def upperBankEnd (α : ℝ) : ℂ := (Real.sqrt (1 + α) : ℂ) * Complex.I
noncomputable def lowerBankEnd (α : ℝ) : ℂ := -(Real.sqrt (1 + α) : ℂ) * Complex.I
noncomputable def rightEnd (α : ℝ) : ℂ := (Real.sqrt (1 - α) : ℂ)

private theorem upperSqrt_positive {a : ℝ} (ha : 0 ≤ a) : upperSqrt (a : ℂ) = (Real.sqrt a : ℂ) := by
  simp [upperSqrt, abs_of_nonneg ha, add_self_div_two]

private theorem lowerSqrt_positive {a : ℝ} (ha : 0 ≤ a) : lowerSqrt (a : ℂ) = (Real.sqrt a : ℂ) := by
  simp [lowerSqrt, abs_of_nonneg ha, add_self_div_two]

noncomputable def liftedUpper {α : ℝ} (hl : -1 < α) (hr : α < 0) : Path (rightEnd α) (upperBankEnd α) where
  toFun t := upperSqrt (upperArc t - (α : ℂ))
  continuous_toFun := continuous_upperSqrt.comp (upperArc.continuous.sub continuous_const)
  source' := by
    rw [upperArc.source, ← Complex.ofReal_one, ← Complex.ofReal_sub, upperSqrt_positive (by linarith)]
    rfl
  target' := by
    rw [upperArc.target, show (-1 : ℂ) - (α : ℂ) = -((1 + α : ℝ) : ℂ) by push_cast; ring,
      upperSqrt_negative (by linarith)]
    rfl

noncomputable def liftedLower {α : ℝ} (hl : -1 < α) (hr : α < 0) : Path (rightEnd α) (lowerBankEnd α) where
  toFun t := lowerSqrt (lowerArc t - (α : ℂ))
  continuous_toFun := continuous_lowerSqrt.comp (lowerArc.continuous.sub continuous_const)
  source' := by
    rw [lowerArc.source, ← Complex.ofReal_one, ← Complex.ofReal_sub, lowerSqrt_positive (by linarith)]
    rfl
  target' := by
    rw [lowerArc.target, show (-1 : ℂ) - (α : ℂ) = -((1 + α : ℝ) : ℂ) by push_cast; ring,
      lowerSqrt_negative (by linarith)]
    rfl

theorem liftedUpper_eq_unfolding {α : ℝ} (hl : -1 < α) (hr : α < 0) (t : I) :
    liftedUpper hl hr t = unfolding α (upperArc t) := by
  apply Eq.symm
  apply sqrt_eq_upperSqrt
  simpa using upperArc_im_nonneg t

private theorem interval_interior {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : t ∈ Ioo (0 : I) 1 :=
  ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm h0), lt_of_le_of_ne (unitInterval.le_one _) h1⟩

theorem liftedLower_eq_unfolding {α : ℝ} (hl : -1 < α) (hr : α < 0) {t : I} (ht : t ≠ 1) :
    liftedLower hl hr t = unfolding α (lowerArc t) := by
  by_cases h : t = 0
  · subst t
    rw [Path.source, lowerArc.source, unfolding, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      sqrt_eq_upperSqrt (by simp), upperSqrt_positive (by linarith)]
    rfl
  apply Eq.symm
  apply sqrt_eq_lowerSqrt
  simpa using lowerArc_im_neg (interval_interior h ht)

@[simp] theorem folding_liftedUpper {α : ℝ} (hl : -1 < α) (hr : α < 0) (t : I) :
    folding α (liftedUpper hl hr t) = upperArc t := by
  rw [liftedUpper_eq_unfolding, folding_unfolding]

@[simp] theorem folding_liftedLower {α : ℝ} (hl : -1 < α) (hr : α < 0) (t : I) :
    folding α (liftedLower hl hr t) = lowerArc t := by
  by_cases h : t = 1
  · subst t
    rw [(liftedLower hl hr).target, lowerArc.target]
    simp only [folding, lowerBankEnd, mul_pow, Complex.I_sq, neg_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ 1 + α by linarith)]
    push_cast
    ring
  rw [liftedLower_eq_unfolding hl hr h, folding_unfolding]

theorem liftedUpper_injective {α : ℝ} (hl : -1 < α) (hr : α < 0) : Function.Injective (liftedUpper hl hr) := by
  intro s t h
  exact upperArc_injective (by simpa only [folding_liftedUpper] using congrArg (folding α) h)

theorem liftedLower_injective {α : ℝ} (hl : -1 < α) (hr : α < 0) : Function.Injective (liftedLower hl hr) := by
  intro s t h
  exact lowerArc_injective (by simpa only [folding_liftedLower] using congrArg (folding α) h)

theorem bankEnds_ne {α : ℝ} (hl : -1 < α) : upperBankEnd α ≠ lowerBankEnd α := by
  intro h
  have hh := congrArg Complex.im h
  simp [upperBankEnd, lowerBankEnd] at hh
  linarith [Real.sqrt_pos.mpr (show 0 < 1 + α by linarith)]

theorem liftedUpper_lower_meet {α : ℝ} (hl : -1 < α) (hr : α < 0) {s t : I}
    (h : liftedUpper hl hr s = liftedLower hl hr t) : s = 0 ∧ t = 0 := by
  have hfold : upperArc s = lowerArc t := by
    simpa only [folding_liftedUpper, folding_liftedLower] using congrArg (folding α) h
  have hmem : upperArc s ∈ range upperArc ∩ range lowerArc := ⟨mem_range_self s, ⟨t,hfold.symm⟩⟩
  rw [upper_lower_intersection] at hmem
  rcases hmem with hpos | hneg
  · exact ⟨upperArc_injective (hpos.trans upperArc.source.symm),
      lowerArc_injective (hfold.symm.trans (hpos.trans lowerArc.source.symm))⟩
  have hs : s = 1 := upperArc_injective (hneg.trans upperArc.target.symm)
  have ht : t = 1 := lowerArc_injective (hfold.symm.trans (hneg.trans lowerArc.target.symm))
  subst s; subst t
  exact (bankEnds_ne hl (by simpa only [Path.target] using h)).elim

end BelgianChocolate.SlitBoundaryGeometry

namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Topology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex

theorem upperArc_im_pos {u : I} (hu : u ∈ Ioo (0 : I) 1) : 0 < (upperArc u).im := by
  have h0 : 0 < (u : ℝ) := hu.1
  have h1 : (u : ℝ) < 1 := hu.2
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
    (show Real.pi * (u : ℝ) < Real.pi by nlinarith [Real.pi_pos])
  change 0 < (upperPoint (Real.pi * (u : ℝ))).im
  simpa [upperPoint, Complex.mul_im, Complex.exp_mul_I, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sin] using
    mul_pos (Real.exp_pos (-Real.sqrt ((Real.pi * (u : ℝ)) * (Real.pi - Real.pi * (u : ℝ))))) hs

theorem liftedUpper_re_pos {α : ℝ} (hl : -1 < α) (hr : α < 0) {t : I} (ht : t ≠ 1) :
    0 < (liftedUpper hl hr t).re := by
  by_cases h : t = 0
  · subst t
    rw [(liftedUpper hl hr).source]; exact Real.sqrt_pos.mpr (by linarith)
  rw [liftedUpper_eq_unfolding]
  apply unfolding_re_pos
  intro hh
  exact (upperArc_im_pos ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm h),
    lt_of_le_of_ne (unitInterval.le_one _) ht⟩).ne' hh.1

theorem liftedLower_re_pos {α : ℝ} (hl : -1 < α) (hr : α < 0) {t : I} (ht : t ≠ 1) :
    0 < (liftedLower hl hr t).re := by
  by_cases h : t = 0
  · subst t
    rw [(liftedLower hl hr).source]; exact Real.sqrt_pos.mpr (by linarith)
  rw [liftedLower_eq_unfolding hl hr ht]
  apply unfolding_re_pos
  intro hh
  exact (lowerArc_im_neg ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm h),
    lt_of_le_of_ne (unitInterval.le_one _) ht⟩).ne hh.1

noncomputable def liftedOuter {α : ℝ} (hl : -1 < α) (hr : α < 0) : Path (upperBankEnd α) (lowerBankEnd α) :=
  (liftedUpper hl hr).symm.trans (liftedLower hl hr)

theorem range_liftedOuter {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    range (liftedOuter hl hr) = range (liftedUpper hl hr) ∪ range (liftedLower hl hr) := by
  rw [liftedOuter, Path.trans_range, Path.symm_range]

private theorem injective_two_arcs {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path x z} (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ {s t : I}, p s = q t → s = 0 ∧ t = 0) : Function.Injective (p.symm.trans q) := by
  intro s t h
  rw [Path.trans_apply, Path.trans_apply] at h; simp only [Path.symm_apply] at h
  split_ifs at h with hs ht ht
  · have h' : 1 - 2 * (s : ℝ) = 1 - 2 * (t : ℝ) :=
      congrArg Subtype.val (hp h)
    exact Subtype.ext (by linarith)
  · obtain ⟨ha,hb⟩ := hmeet h
    have ha' : 1 - 2 * (s : ℝ) = 0 := congrArg Subtype.val ha
    have hb' : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val hb
    exact Subtype.ext (by linarith)
  · obtain ⟨ha,hb⟩ := hmeet h.symm
    have ha' : 1 - 2 * (t : ℝ) = 0 := congrArg Subtype.val ha
    have hb' : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val hb
    exact Subtype.ext (by linarith)
  · have h' : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 :=
      congrArg Subtype.val (hq h)
    exact Subtype.ext (by linarith)

theorem liftedOuter_injective {α : ℝ} (hl : -1 < α) (hr : α < 0) : Function.Injective (liftedOuter hl hr) :=
  injective_two_arcs (liftedUpper_injective hl hr) (liftedLower_injective hl hr) (liftedUpper_lower_meet hl hr)

/-- The two physical slit banks make one vertical segment, meeting at zero. -/
noncomputable def bankPath (α : ℝ) : Path (upperBankEnd α) (lowerBankEnd α) where
  toFun t := (((1 - 2 * (t : ℝ)) * Real.sqrt (1 + α) : ℝ) : ℂ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by simp [upperBankEnd]
  target' := by norm_num [lowerBankEnd]

theorem bankPath_im (α : ℝ) (t : I) : (bankPath α t).im = (1 - 2 * (t : ℝ)) * Real.sqrt (1 + α) := by
  simp [bankPath]

theorem bankPath_injective {α : ℝ} (hl : -1 < α) : Function.Injective (bankPath α) := by
  intro s t h
  have hh := congrArg Complex.im h
  rw [bankPath_im, bankPath_im] at hh
  have he := mul_right_cancel₀ (Real.sqrt_pos.mpr (show 0 < 1 + α by linarith)).ne' hh
  exact Subtype.ext (by linarith)

theorem bankPath_re (α : ℝ) (t : I) : (bankPath α t).re = 0 := by simp [bankPath]

theorem range_bankPath {α : ℝ} (hl : -1 < α) :
    range (bankPath α) = {u | u.re = 0 ∧ |u.im| ≤ Real.sqrt (1 + α)} := by
  ext u
  have hpos : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr (by linarith)
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨bankPath_re _ _, ?_⟩
    rw [bankPath_im, abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_left hpos.le (abs_le.mpr ⟨by linarith [t.property.2], by linarith [t.property.1]⟩)
  · rintro ⟨hu,hb⟩
    obtain ⟨hy₀, hy₁⟩ := abs_le.mp hb
    let t := (Real.sqrt (1 + α) - u.im) / (2 * Real.sqrt (1 + α))
    have hden : 0 < 2 * Real.sqrt (1 + α) := by positivity
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy₁) hden.le, (div_le_one hden).mpr (by linarith)⟩
    refine ⟨⟨t, ht⟩, Complex.ext (by rw [bankPath_re, hu]) ?_⟩
    rw [bankPath_im]
    change (1 - 2 * t) * Real.sqrt (1 + α) = u.im
    dsimp [t]; field_simp; ring

theorem liftedOuter_bankPath_inter {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    range (liftedOuter hl hr) ∩ range (bankPath α) = {upperBankEnd α, lowerBankEnd α} := by
  apply Subset.antisymm
  · rintro u ⟨houter, hbank⟩
    rw [range_bankPath hl] at hbank
    have hzero := hbank.1
    rw [range_liftedOuter] at houter
    rcases houter with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · by_cases ht : t = 1
      · subst t; rw [(liftedUpper hl hr).target]; exact mem_insert _ _
      exact ((liftedUpper_re_pos hl hr ht).ne' hzero).elim
    · by_cases ht : t = 1
      · subst t; rw [(liftedLower hl hr).target]; exact mem_insert_of_mem _ rfl
      exact ((liftedLower_re_pos hl hr ht).ne' hzero).elim
  · rintro u (rfl | rfl)
    · exact ⟨⟨0, (liftedOuter hl hr).source⟩, ⟨0, (bankPath α).source⟩⟩
    · exact ⟨⟨1, (liftedOuter hl hr).target⟩, ⟨1, (bankPath α).target⟩⟩

noncomputable def unfoldedBoundary {α : ℝ} (hl : -1 < α) (hr : α < 0) : Set ℂ :=
  range (liftedOuter hl hr) ∪ range (bankPath α)

theorem unfoldedBoundary_isJordanCurve {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    TauCeti.IsJordanCurve (unfoldedBoundary hl hr) :=
  TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
    (liftedOuter_injective hl hr) (bankPath_injective hl) (liftedOuter_bankPath_inter hl hr)

end BelgianChocolate.SlitBoundaryGeometry

/-! The right-half-plane quadratic preimage is exactly the inside of the
three-arc Jordan curve, including its two distinct lifts of the physical point -1. -/
namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Metric Topology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex

def unfoldedDomain (α : ℝ) : Set ℂ := {u | 0 < u.re ∧ folding α u ∈ radialDomain}

theorem unfolding_image_candidateSlit (α : ℝ) : unfolding α '' candidateSlit α = unfoldedDomain α := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨unfolding_re_pos_on_finiteSlit radialDomain_subset_ball hz, (folding_unfolding α z).symm ▸ hz.1⟩
  · rintro u ⟨hu,hz⟩
    refine ⟨folding α u, ⟨hz, ?_⟩, unfolding_folding_of_re_pos hu⟩
    intro h
    exact folding_not_mem_negativeRay hu ⟨h.1, h.2.2⟩

theorem unfoldedDomain_isOpen (α : ℝ) : IsOpen (unfoldedDomain α) :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter
    (isOpen_radialDomain.preimage (differentiable_folding α).continuous)

theorem unfolding_zero_mem {α : ℝ} (hr : α < 0) : unfolding α 0 ∈ unfoldedDomain α := by
  rw [← unfolding_image_candidateSlit]
  refine ⟨0, ⟨zero_mem_radialDomain, ?_⟩, rfl⟩
  intro h
  exact hr.not_ge (by simpa using h.2.2)

theorem unfoldedDomain_isBounded {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    Bornology.IsBounded (unfoldedDomain α) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2, fun u hu ↦ ?_⟩
  have h := mem_ball_zero_iff.mp (radialDomain_subset_ball hu.2)
  have hsq : u ^ 2 = folding α u - (α : ℂ) := by simp [folding]
  have hb := norm_sub_le (folding α u) (α : ℂ)
  rw [← hsq, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr] at hb
  nlinarith [norm_nonneg u]

theorem frontier_radialDomain_eq_arcs : frontier radialDomain = range upperArc ∪ range lowerArc := by
  rw [frontier_radialDomain, range_upperArc, range_lowerArc]
  ext
  simp only [mem_union]
  tauto

theorem folded_mem_frontier_of_mem_liftedOuter {α : ℝ} (hl : -1 < α) (hr : α < 0) {u : ℂ}
    (hu : u ∈ range (liftedOuter hl hr)) : folding α u ∈ frontier radialDomain := by
  rw [range_liftedOuter] at hu
  rw [frontier_radialDomain_eq_arcs]
  rcases hu with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [folding_liftedUpper]; exact Or.inl (mem_range_self t)
  · rw [folding_liftedLower]; exact Or.inr (mem_range_self t)

theorem disjoint_unfoldedDomain_boundary {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    Disjoint (unfoldedDomain α) (unfoldedBoundary hl hr) := by
  rw [disjoint_left]
  intro u hu hb
  rcases hb with ho | hb
  · have hf := folded_mem_frontier_of_mem_liftedOuter hl hr ho
    exact hf.2 (isOpen_radialDomain.interior_eq.symm ▸ hu.2)
  rw [range_bankPath hl] at hb; exact hu.1.ne' hb.1

theorem frontier_unfoldedDomain_subset {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    frontier (unfoldedDomain α) ⊆ unfoldedBoundary hl hr := by
  intro u hu
  have hre : 0 ≤ u.re := closure_minimal (show unfoldedDomain α ⊆ {v : ℂ | 0 ≤ v.re} from fun _ hv ↦ hv.1.le)
    (isClosed_le continuous_const continuous_re) hu.1
  have hfold : folding α u ∈ closure radialDomain :=
    (differentiable_folding α).continuous.closure_preimage_subset radialDomain
      (closure_mono (show unfoldedDomain α ⊆ folding α ⁻¹' radialDomain from fun _ hv ↦ hv.2) hu.1)
  rcases hre.eq_or_lt with h0 | hp
  · right
    rw [range_bankPath hl]
    refine ⟨h0.symm, ?_⟩
    have hclosed : closure radialDomain ⊆ closedBall (0 : ℂ) 1 :=
      closure_minimal (radialDomain_subset_ball.trans ball_subset_closedBall) isClosed_closedBall
    have hb := (Complex.abs_re_le_norm (folding α u)).trans (mem_closedBall_zero_iff.mp (hclosed hfold))
    have hlow := (abs_le.mp hb).1
    simp [folding, pow_two, Complex.mul_re, h0.symm] at hlow
    have hs := Real.sq_sqrt (show 0 ≤ 1 + α by linarith)
    have ha := sq_abs u.im
    nlinarith [abs_nonneg u.im, Real.sqrt_nonneg (1 + α)]
  · left
    rw [range_liftedOuter]
    have hfr : folding α u ∈ frontier radialDomain :=
      ⟨hfold, fun hi ↦ hu.2 ((unfoldedDomain_isOpen α).interior_eq.symm ▸
        ⟨hp, (isOpen_radialDomain.interior_eq ▸ hi)⟩)⟩
    rw [frontier_radialDomain_eq_arcs] at hfr
    rcases hfr with ⟨t,he⟩ | ⟨t,he⟩
    · left
      refine ⟨t, ?_⟩
      rw [liftedUpper_eq_unfolding, he, unfolding_folding_of_re_pos hp]
    · right
      have ht : t ≠ 1 := by
        rintro rfl
        rw [lowerArc.target] at he
        apply folding_not_mem_negativeRay hp
        rw [← he]; exact ⟨by simp, by simpa using hl.le⟩
      refine ⟨t, ?_⟩
      rw [liftedLower_eq_unfolding hl hr ht, he, unfolding_folding_of_re_pos hp]

/-- A bounded nonempty open set missing a Jordan curve and having its frontier
contained in that curve is precisely its inside. -/
theorem eq_jordan_inside_of_frontier_subset {U C : Set ℂ} (hJ : TauCeti.IsJordanCurve C)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hd : Disjoint U C) (hf : frontier U ⊆ C) : U = TauCeti.filledHull C \ C := by
  have hsub : U ⊆ TauCeti.filledHull C \ C := fun _ h ↦
    ⟨TauCeti.subset_filledHull_of_frontier_subset hb hf h, disjoint_left.mp hd h⟩
  apply Subset.antisymm hsub
  let V := TauCeti.filledHull C \ C
  let _ : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp
    hJ.isConnected_filledHull_sdiff.isPreconnected
  have hc : IsClopen ((Subtype.val : V → ℂ) ⁻¹' U) :=
    isClopen_preimage_val ho (disjoint_left.mpr fun _ hx hy ↦ hy.2 (hf hx))
  obtain ⟨x,hx⟩ := hn
  have he := hc.eq_univ ⟨⟨x,hsub hx⟩,hx⟩
  intro y hy
  exact (show (⟨y,hy⟩ : V) ∈ (Subtype.val : V → ℂ) ⁻¹' U by rw [he]; trivial)

theorem unfoldedDomain_eq_inside {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    unfoldedDomain α = TauCeti.filledHull (unfoldedBoundary hl hr) \ unfoldedBoundary hl hr :=
  eq_jordan_inside_of_frontier_subset (unfoldedBoundary_isJordanCurve hl hr)
    (unfoldedDomain_isOpen α) (unfoldedDomain_isBounded hl hr) ⟨_, unfolding_zero_mem hr⟩
    (disjoint_unfoldedDomain_boundary hl hr) (frontier_unfoldedDomain_subset hl hr)

theorem frontier_unfoldedDomain {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    frontier (unfoldedDomain α) = unfoldedBoundary hl hr := by
  rw [unfoldedDomain_eq_inside hl hr, (unfoldedBoundary_isJordanCurve hl hr).frontier_filledHull_sdiff]

theorem unfoldedDomain_isJordanDomain {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    TauCeti.IsJordanDomain (unfoldedDomain α) := by
  rw [unfoldedDomain_eq_inside hl hr]
  exact (unfoldedBoundary_isJordanCurve hl hr).isJordanDomain_filledHull_sdiff

end BelgianChocolate.SlitBoundaryGeometry

/-! Centered Riemann charts of the actual square-root unfolding. -/
namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Metric Topology BelgianChocolate.SlitSquareRoot

structure CenteredUnfoldedChart (α : ℝ) (F : ℂ → ℂ) : Prop where
  zero : F 0 = unfolding α 0
  holomorphic : DifferentiableOn ℂ F (ball 0 1)
  interior_bij : BijOn F (ball 0 1) (unfoldedDomain α)
  closed_continuous : ContinuousOn F (closedBall 0 1)
  closed_bij : BijOn F (closedBall 0 1) (closure (unfoldedDomain α))
  frontier_bij : BijOn F (sphere 0 1) (frontier (unfoldedDomain α))

theorem exists_centeredUnfoldedChart {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    ∃ F : ℂ → ℂ, CenteredUnfoldedChart α F := by
  have hJ := unfoldedDomain_isJordanDomain hl hr
  let _ : LocallyConnectedSpace (frontier (unfoldedDomain α)) :=
    hJ.isJordanCurve_frontier.locallyConnectedSpace
  obtain ⟨F, hc, hd, hbij, hz⟩ :=
    TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier_of_mem
      hJ.isOpen hJ.isSimplyConnected hJ.isBounded (unfolding_zero_mem hr)
  have hi := hbij.image_eq
  have hI : InjOn F (closedBall 0 1) :=
    TauCeti.injOn_closedBall_of_isJordanCurve_frontier (by norm_num) hd hbij.injOn
      (by rw [hi]; exact hJ.isBounded) (by rw [hi]; exact hJ.isJordanCurve_frontier) hc
      (fun _ _ => rfl)
  refine ⟨F, hz, hd, hbij, hc, ?_, ?_⟩
  · have h := TauCeti.bijOn_closure_closure_image (isBounded_ball (x := (0 : ℂ)) (r := 1))
      (by simpa only [closure_ball _ one_ne_zero] using hc) (fun _ _ => rfl)
      (by simpa only [closure_ball _ one_ne_zero] using hI)
    simpa only [closure_ball _ one_ne_zero, hi] using h
  · have hf := TauCeti.image_frontier_eq_frontier_image isOpen_ball
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd hbij.injOn
      (by simpa only [closure_ball _ one_ne_zero] using hc) (fun _ _ => rfl)
    rw [frontier_ball _ one_ne_zero, hi] at hf
    rw [← hf]; exact (hI.mono sphere_subset_closedBall).bijOn_image

theorem folding_bijOn_unfoldedDomain (α : ℝ) : BijOn (folding α) (unfoldedDomain α) (candidateSlit α) := by
  rw [← unfolding_image_candidateSlit]
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [folding_unfolding] using hz
  constructor
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    simp only [folding_unfolding] at he
    rw [he]
  · intro z hz
    exact ⟨unfolding α z, ⟨z,hz,rfl⟩, folding_unfolding α z⟩

/-- Folding the chart gives a conformal parametrization of the physical slit
interior and identifies the normalized origin in physical coordinates. -/
theorem CenteredUnfoldedChart.folded_interior {α : ℝ} {F : ℂ → ℂ} (h : CenteredUnfoldedChart α F) :
    (folding α ∘ F) 0 = 0 ∧ DifferentiableOn ℂ (folding α ∘ F) (ball 0 1) ∧
      BijOn (folding α ∘ F) (ball 0 1) (candidateSlit α) := by
  exact ⟨by simp [h.zero], (differentiable_folding α).comp_differentiableOn h.holomorphic,
    (folding_bijOn_unfoldedDomain α).comp h.interior_bij⟩

end BelgianChocolate.SlitBoundaryGeometry

/-! Fibers of the closed chart after folding to physical coordinates.
The slit banks coalesce, while the two attachment points are distinct. -/
namespace BelgianChocolate.SlitBoundaryGeometry
open Complex Set Metric Topology
open scoped unitInterval
open BelgianChocolate.SlitSquareRoot BelgianChocolate.SlitStarConvex

theorem folding_eq_iff {α : ℝ} {u v : ℂ} : folding α u = folding α v ↔ u = v ∨ u = -v := by
  change u ^ 2 + (α : ℂ) = v ^ 2 + (α : ℂ) ↔ _
  rw [add_left_inj]
  constructor
  · intro he
    have h : (u - v) * (u + v) = 0 := by linear_combination he
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right; linear_combination h
  · rintro (rfl | rfl) <;> ring

theorem folding_fiber (α : ℝ) (z : ℂ) : (folding α) ⁻¹' {z} = {unfolding α z, -(unfolding α z)} := by
  ext u
  change folding α u = z ↔ u = unfolding α z ∨ u = -unfolding α z
  nth_rw 1 [← folding_unfolding α z]
  exact folding_eq_iff

theorem folding_upperBankEnd {α : ℝ} (hl : -1 < α) (hr : α < 0) : folding α (upperBankEnd α) = -1 := by
  simpa only [(liftedUpper hl hr).target, upperArc.target] using folding_liftedUpper hl hr 1

theorem folding_lowerBankEnd {α : ℝ} (hl : -1 < α) (hr : α < 0) : folding α (lowerBankEnd α) = -1 := by
  simpa only [(liftedLower hl hr).target, lowerArc.target] using folding_liftedLower hl hr 1

theorem folding_rightEnd {α : ℝ} (hl : -1 < α) (hr : α < 0) : folding α (rightEnd α) = 1 := by
  simpa only [(liftedUpper hl hr).source, upperArc.source] using folding_liftedUpper hl hr 0

theorem folding_neg_one_fiber {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    folding α ⁻¹' ({-1} : Set ℂ) = {upperBankEnd α, lowerBankEnd α} := by
  ext u
  change folding α u = -1 ↔ u = upperBankEnd α ∨ u = lowerBankEnd α
  rw [← folding_upperBankEnd hl hr, folding_eq_iff]; simp [upperBankEnd, lowerBankEnd]

theorem folding_re_of_re_zero {α : ℝ} {u : ℂ} (hu : u.re = 0) : (folding α u).re = α - u.im ^ 2 := by
  simp [folding, pow_two, Complex.mul_re, hu]; ring

theorem folding_im_of_re_zero {α : ℝ} {u : ℂ} (hu : u.re = 0) :
    (folding α u).im = 0 := by simp [folding, pow_two, Complex.mul_im, hu]

theorem folding_image_bankPath {α : ℝ} (hl : -1 < α) : folding α '' range (bankPath α) = negativeSlit α := by
  rw [range_bankPath hl]
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu, hbound⟩, rfl⟩
    refine ⟨folding_im_of_re_zero hu, ?_, ?_⟩ <;> rw [folding_re_of_re_zero hu]
    · have hs := Real.sq_sqrt (show 0 ≤ 1 + α by linarith)
      have he := sq_le_sq' (abs_le.mp hbound).1 (abs_le.mp hbound).2
      nlinarith
    · nlinarith [sq_nonneg u.im]
  · rintro z ⟨hz,hz₀,hz₁⟩
    let y := Real.sqrt (α - z.re)
    let u : ℂ := (y : ℂ) * Complex.I
    have hre : u.re = 0 := by simp [u]
    have him : u.im = y := by simp [u]
    have hy : y ^ 2 = α - z.re := Real.sq_sqrt (sub_nonneg.mpr hz₁)
    refine ⟨u, ⟨hre, ?_⟩, Complex.ext ?_ ?_⟩
    · rw [him, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [folding_re_of_re_zero hre, him, hy]; ring
    · rw [folding_im_of_re_zero hre, hz]

theorem folding_image_liftedOuter {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    folding α '' range (liftedOuter hl hr) = frontier radialDomain := by
  rw [range_liftedOuter, image_union, ← range_comp, ← range_comp, frontier_radialDomain_eq_arcs]
  simp only [Function.comp_def, folding_liftedUpper, folding_liftedLower]

theorem folding_image_frontier {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    folding α '' frontier (unfoldedDomain α) = frontier radialDomain ∪ negativeSlit α := by
  rw [frontier_unfoldedDomain hl hr, unfoldedBoundary, image_union,
    folding_image_liftedOuter hl hr, folding_image_bankPath hl]

theorem CenteredUnfoldedChart.finite_folded_fiber {α : ℝ} {F : ℂ → ℂ} (h : CenteredUnfoldedChart α F) (z : ℂ) :
    (sphere (0 : ℂ) 1 ∩ (folding α ∘ F) ⁻¹' {z}).Finite := by
  apply Set.Finite.of_finite_image _ (h.frontier_bij.injOn.mono inter_subset_left)
  apply (Set.toFinite ({unfolding α z, -unfolding α z} : Set ℂ)).subset
  rintro _ ⟨w, hw, rfl⟩
  rw [← folding_fiber]; exact hw.2

theorem CenteredUnfoldedChart.physical_boundary_image {α : ℝ} {F : ℂ → ℂ}
    (h : CenteredUnfoldedChart α F) (hl : -1 < α) (hr : α < 0) :
    (folding α ∘ F) '' sphere 0 1 = frontier radialDomain ∪ negativeSlit α := by
  change (fun z ↦ folding α (F z)) '' sphere 0 1 = _
  rw [← image_image (folding α) F, h.frontier_bij.image_eq, folding_image_frontier hl hr]

theorem upperBankEnd_mem_frontier {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    upperBankEnd α ∈ frontier (unfoldedDomain α) := by
  rw [frontier_unfoldedDomain hl hr]; exact Or.inr ⟨0, (bankPath α).source⟩

theorem lowerBankEnd_mem_frontier {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    lowerBankEnd α ∈ frontier (unfoldedDomain α) := by
  rw [frontier_unfoldedDomain hl hr]; exact Or.inr ⟨1, (bankPath α).target⟩

theorem rightEnd_mem_frontier {α : ℝ} (hl : -1 < α) (hr : α < 0) :
    rightEnd α ∈ frontier (unfoldedDomain α) := by
  rw [frontier_unfoldedDomain hl hr]
  left; rw [range_liftedOuter]
  exact Or.inl ⟨0, (liftedUpper hl hr).source⟩

end BelgianChocolate.SlitBoundaryGeometry
