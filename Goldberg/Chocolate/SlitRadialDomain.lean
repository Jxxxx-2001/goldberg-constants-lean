import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv
import Goldberg.Chocolate.ComparisonGraph
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Topology.JordanCurve.Path
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Convex.PathConnected

/-! A radial negative slit preserves star convexity at the origin.
The candidate outer domain's star convexity is an explicit input. -/
namespace BelgianChocolate.SlitStarConvex
open Set Metric Complex

/-- The closed negative real ray ending at `α`. -/
def negativeRay (α : ℝ) : Set ℂ := {z | z.im = 0 ∧ z.re ≤ α}

/-- The finite real slit from `-1` to `α`, in physical complex coordinates. -/
def negativeSlit (α : ℝ) : Set ℂ := {z | z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ α}

/-- Inside the open unit disc the infinite ray and the finite slit remove exactly the same points. -/
theorem remove_negativeSlit_eq_remove_negativeRay {G : Set ℂ} (hG : G ⊆ ball 0 1) (α : ℝ) :
    G \ negativeSlit α = G \ negativeRay α := by
  ext z
  constructor
  · rintro ⟨hz, hnot⟩
    refine ⟨hz, fun hray => ?_⟩
    apply hnot
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp (hG hz)
    have hr := Complex.re_le_norm (-z)
    simp only [Complex.neg_re, norm_neg] at hr; exact ⟨hray.1, by linarith, hray.2⟩
  · rintro ⟨hz, hnot⟩
    exact ⟨hz, fun hslit => hnot ⟨hslit.1, hslit.2.2⟩⟩

end BelgianChocolate.SlitStarConvex

/-! The concrete square-root unfolding of a negative slit. Boundary prime-end
identifications and the Jordan property of an unfolded candidate remain separate. -/
namespace BelgianChocolate.SlitSquareRoot
open Complex Set Topology BelgianChocolate.SlitStarConvex

noncomputable def unfolding (α : ℝ) (z : ℂ) : ℂ := Complex.sqrt (z - (α : ℂ))
noncomputable def folding (α : ℝ) (u : ℂ) : ℂ := u ^ 2 + (α : ℂ)

theorem sub_mem_slitPlane_iff (α : ℝ) (z : ℂ) : z - (α : ℂ) ∈ Complex.slitPlane ↔ z ∉ negativeRay α := by
  change (0 < (z - (α : ℂ)).re ∨ (z - (α : ℂ)).im ≠ 0) ↔ ¬(z.im = 0 ∧ z.re ≤ α)
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, sub_pos, not_and_or, not_le]
  tauto

/-- The slit is unfolded into the open right half-plane, including all
nonreal points and the real interval to the right of its tip. -/
theorem unfolding_re_pos {α : ℝ} {z : ℂ} (hz : z ∉ negativeRay α) : 0 < (unfolding α z).re :=
  (Complex.sqrt_re_pos_iff _).mpr ((sub_mem_slitPlane_iff α z).mpr hz)

@[simp] theorem folding_unfolding (α : ℝ) (z : ℂ) : folding α (unfolding α z) = z := by
  simp [folding, unfolding, Complex.sq_sqrt]

/-- The principal branch is the inverse of squaring throughout that half-plane. -/
@[simp] theorem unfolding_folding_of_re_pos {α : ℝ} {u : ℂ} (hu : 0 < u.re) :
    unfolding α (folding α u) = u := by
  have hs : (unfolding α (folding α u)) ^ 2 = u ^ 2 := by simp [unfolding, folding, Complex.sq_sqrt]
  have hf : (unfolding α (folding α u) - u) * (unfolding α (folding α u) + u) = 0 := by
    calc
      _ = (unfolding α (folding α u)) ^ 2 - u ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hs
  rcases mul_eq_zero.mp hf with hminus | hplus
  · exact sub_eq_zero.mp hminus
  · have hr := congrArg Complex.re hplus
    simp only [Complex.add_re, Complex.zero_re] at hr
    have hnonneg : 0 ≤ (unfolding α (folding α u)).re := Complex.sqrt_re_nonneg _
    linarith

theorem folding_not_mem_negativeRay {α : ℝ} {u : ℂ} (hu : 0 < u.re) : folding α u ∉ negativeRay α := by
  apply (sub_mem_slitPlane_iff α _).mp
  apply (Complex.sqrt_re_pos_iff _).mp
  change 0 < (unfolding α (folding α u)).re
  rw [unfolding_folding_of_re_pos hu]; exact hu

/-- The inverse polynomial is entire. -/
theorem differentiable_folding (α : ℝ) : Differentiable ℂ (folding α) := by
  unfold folding; fun_prop

/-- In a candidate subdomain of the unit disc, the finite slit uses this same
analytic branch and has strictly positive unfolded real part. -/
theorem unfolding_re_pos_on_finiteSlit {G : Set ℂ} {α : ℝ} (hG : G ⊆ Metric.ball 0 1)
    {z : ℂ} (hz : z ∈ G \ negativeSlit α) : 0 < (unfolding α z).re := by
  rw [remove_negativeSlit_eq_remove_negativeRay hG] at hz; exact unfolding_re_pos hz.2

end BelgianChocolate.SlitSquareRoot

/-! Concrete outer Jordan boundary for the balanced-slit candidate.
This file does not construct the slit prime ends or harmonic measure. -/
namespace BelgianChocolate.SlitBoundaryGeometry

open Complex Metric Set unitInterval
open scoped Topology

noncomputable def upperPoint (θ : ℝ) : ℂ :=
  (Real.exp (-Real.sqrt (θ * (Real.pi - θ))) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

@[simp] theorem upperPoint_zero : upperPoint 0 = 1 := by simp [upperPoint]
@[simp] theorem upperPoint_pi : upperPoint Real.pi = -1 := by simp [upperPoint, Complex.exp_pi_mul_I]

theorem continuous_upperPoint : Continuous upperPoint := by unfold upperPoint; fun_prop

theorem norm_upperPoint (θ : ℝ) : ‖upperPoint θ‖ = Real.exp (-Real.sqrt (θ * (Real.pi - θ))) := by
  simp [upperPoint, Complex.norm_exp, Complex.mul_re]

/-- The curved boundary stays outside the circle of radius `exp(-π/2)`. -/
theorem norm_upperPoint_bounds {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    Real.exp (-(Real.pi / 2)) ≤ ‖upperPoint θ‖ ∧ ‖upperPoint θ‖ ≤ 1 := by
  have hp : 0 ≤ θ * (Real.pi - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (θ * (Real.pi - θ))
  have hbound : Real.sqrt (θ * (Real.pi - θ)) ≤ Real.pi / 2 := by
    nlinarith [sq_nonneg (θ - Real.pi / 2), Real.pi_pos]
  rw [norm_upperPoint]
  constructor
  · exact Real.exp_le_exp.mpr (neg_le_neg hbound)
  · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hn)

/-- The closed curved arc from `1` to `-1`. -/
noncomputable def upperArc : Path (1 : ℂ) (-1) where
  toFun u := upperPoint (Real.pi * (u : ℝ))
  continuous_toFun := continuous_upperPoint.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- The closed lower unit semicircle with the same declared endpoints. -/
noncomputable def lowerArc : Path (1 : ℂ) (-1) where
  toFun u := Complex.exp (((-(Real.pi * (u : ℝ))) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_neg_pi_mul_I]

private theorem norm_polar (r θ : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  simp [Complex.norm_exp, Complex.mul_re, abs_of_nonneg hr]

private theorem polar_angle_unique {r s θ φ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Icc 0 Real.pi) (hφ : φ ∈ Icc 0 Real.pi) (h : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) : θ = φ := by
  have hrs : r = s := by
    have hn := congrArg norm h
    simpa only [norm_polar _ _ hr.le, norm_polar _ _ hs.le] using hn
  subst s
  have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h
  apply eq_of_circleMap_eq (c := (0 : ℂ)) (R := 1) (by norm_num)
  · rw [abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2, Real.pi_pos]
  · simpa [circleMap] using he

theorem upperArc_injective : Function.Injective upperArc := by
  intro u v huv
  have hu : Real.pi * (u : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le u.property.1, by nlinarith [v.property.2, u.property.2, Real.pi_pos]⟩
  have hv : Real.pi * (v : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le v.property.1, by nlinarith [v.property.2, Real.pi_pos]⟩
  have hθ := polar_angle_unique (Real.exp_pos _) (Real.exp_pos _) hu hv huv
  apply Subtype.ext
  nlinarith [Real.pi_pos]

@[simp] theorem norm_lowerArc (u : I) : ‖lowerArc u‖ = 1 := by
  simp [lowerArc, Complex.norm_exp, Complex.mul_re]

theorem lowerArc_injective : Function.Injective lowerArc := by
  intro u v huv
  have he : circleMap (0 : ℂ) 1 (-(Real.pi * (u : ℝ))) =
      circleMap 0 1 (-(Real.pi * (v : ℝ))) := by simpa [circleMap, lowerArc] using huv
  have hangle := eq_of_circleMap_eq (by norm_num : (1 : ℝ) ≠ 0) (h := he) (by
    rw [abs_lt]
    constructor <;> nlinarith [u.property.1, u.property.2, v.property.1, v.property.2, Real.pi_pos])
  apply Subtype.ext
  nlinarith [Real.pi_pos]

private theorem upperArc_norm_one_endpoints {u : I} (hu : ‖upperArc u‖ = 1) : u = 0 ∨ u = 1 := by
  change ‖upperPoint (Real.pi * (u : ℝ))‖ = 1 at hu
  rw [norm_upperPoint, ← Real.exp_zero] at hu
  have hu := Real.exp_injective hu
  have hp : 0 ≤ (Real.pi * (u : ℝ)) * (Real.pi - Real.pi * (u : ℝ)) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le u.property.1) (by nlinarith [u.property.2, Real.pi_pos])
  have hs := Real.sq_sqrt hp
  have hprod : (Real.pi * (u : ℝ)) * (Real.pi - Real.pi * (u : ℝ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h | h
  · left; apply Subtype.ext; change (u : ℝ) = 0; nlinarith [Real.pi_pos]
  · right; apply Subtype.ext; change (u : ℝ) = 1; nlinarith [Real.pi_pos]

/-- The curved arc and the lower circle meet only at their two endpoints. -/
theorem upper_lower_intersection : range upperArc ∩ range lowerArc = {(1 : ℂ), -1} := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    have hu : ‖upperArc u‖ = 1 := by rw [← hv, norm_lowerArc]
    rcases upperArc_norm_one_endpoints hu with rfl | rfl <;> simp
  · intro z hz
    rcases hz with rfl | rfl
    · exact ⟨⟨0, upperArc.source⟩, ⟨0, lowerArc.source⟩⟩
    · exact ⟨⟨1, upperArc.target⟩, ⟨1, lowerArc.target⟩⟩

/-- The upper path closes exactly the curved edge used by the marking module. -/
theorem range_upperArc : range upperArc = {(1 : ℂ), -1} ∪ MarkedRealAxis.curvedEdge := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, rfl⟩
    by_cases hu₀ : u = 0
    · subst u; simp
    by_cases hu₁ : u = 1
    · subst u; simp
    have hu : (u : ℝ) ∈ Ioo 0 1 := by
      constructor
      · by_contra! h
        apply hu₀
        apply Subtype.ext
        change (u : ℝ) = 0; linarith [u.property.1]
      · by_contra! h
        apply hu₁
        apply Subtype.ext
        change (u : ℝ) = 1; linarith [u.property.2]
    right
    refine ⟨Real.pi * (u : ℝ), ⟨mul_pos Real.pi_pos hu.1, ?_⟩, rfl⟩
    simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 Real.pi_pos
  · intro z hz
    rcases hz with hz | ⟨θ, hθ, rfl⟩
    · rcases hz with rfl | rfl
      · exact ⟨0, upperArc.source⟩
      · exact ⟨1, upperArc.target⟩
    · refine ⟨⟨θ / Real.pi, ⟨(div_pos hθ.1 Real.pi_pos).le,
          (div_le_one Real.pi_pos).mpr hθ.2.le⟩⟩, ?_⟩
      change upperPoint (Real.pi * (θ / Real.pi)) = upperPoint θ
      congr 1
      field_simp

/-- A parameterized open lower unit semicircle, with angle between `-π` and `0`. -/
def lowerEdge : Set ℂ := {w | ∃ θ ∈ Ioo 0 Real.pi, w = Complex.exp ((-(θ : ℂ)) * Complex.I)}

theorem range_lowerArc : range lowerArc = {(1 : ℂ), -1} ∪ lowerEdge := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, rfl⟩
    by_cases hu₀ : u = 0
    · subst u; simp
    by_cases hu₁ : u = 1
    · subst u; simp
    have hu : (u : ℝ) ∈ Ioo 0 1 := by
      constructor
      · by_contra! h
        apply hu₀
        apply Subtype.ext
        change (u : ℝ) = 0; linarith [u.property.1]
      · by_contra! h
        apply hu₁
        apply Subtype.ext
        change (u : ℝ) = 1; linarith [u.property.2]
    right
    refine ⟨Real.pi * (u : ℝ), ⟨mul_pos Real.pi_pos hu.1, ?_⟩, ?_⟩
    · simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 Real.pi_pos
    · simp [lowerArc]
  · intro z hz
    rcases hz with hz | ⟨θ, hθ, rfl⟩
    · rcases hz with rfl | rfl
      · exact ⟨0, lowerArc.source⟩
      · exact ⟨1, lowerArc.target⟩
    · refine ⟨⟨θ / Real.pi, ⟨(div_pos hθ.1 Real.pi_pos).le,
          (div_le_one Real.pi_pos).mpr hθ.2.le⟩⟩, ?_⟩
      have hangle : (Real.pi : ℂ) * ((θ : ℂ) / (Real.pi : ℂ)) = (θ : ℂ) := by field_simp
      simp [lowerArc, hangle]

end BelgianChocolate.SlitBoundaryGeometry

/-! The radial domain bounded by the two prescribed arcs and its negative slit. -/

namespace BelgianChocolate.SlitBoundaryGeometry

open Complex Metric Set Filter Topology BelgianChocolate.SlitStarConvex

private noncomputable def angle (z : ℂ) : ℝ := Real.arccos (z.re / ‖z‖)
private noncomputable def upperRadius (z : ℂ) : ℝ := Real.exp (-Real.sqrt (angle z * (Real.pi - angle z)))

/-- Direction-dependent positive radius of the prescribed outer boundary. -/
noncomputable def radialRadius (z : ℂ) : ℝ := if 0 < z.im then upperRadius z else 1

/-- The open interior of the boundary, written using the radial inequality. -/
def radialDomain : Set ℂ := {z | ‖z‖ < radialRadius z}

/-- The candidate domain with the prescribed real slit. -/
def candidateSlit (α : ℝ) : Set ℂ := radialDomain \ negativeSlit α

theorem radialRadius_eq_norm_upperPoint {z : ℂ} (h : 0 < z.im) : radialRadius z = ‖upperPoint z.arg‖ := by
  rw [radialRadius, ite_eq_left h, norm_upperPoint, upperRadius, angle, Complex.arg_of_im_pos h]

theorem radialRadius_bounds (z : ℂ) : Real.exp (-(Real.pi / 2)) ≤ radialRadius z ∧ radialRadius z ≤ 1 := by
  by_cases h : 0 < z.im
  · rw [radialRadius_eq_norm_upperPoint h]
    exact norm_upperPoint_bounds ⟨Complex.arg_nonneg_iff.mpr h.le, Complex.arg_le_pi _⟩
  · rw [radialRadius, ite_eq_right h]
    exact ⟨Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]), le_rfl⟩

theorem radialRadius_pos (z : ℂ) : 0 < radialRadius z := (Real.exp_pos _).trans_le (radialRadius_bounds z).1

theorem radialDomain_subset_ball : radialDomain ⊆ ball (0 : ℂ) 1 :=
  fun z hz ↦ mem_ball_zero_iff.mpr (hz.trans_le (radialRadius_bounds z).2)

theorem innerBall_subset_radialDomain : ball (0 : ℂ) (Real.exp (-(Real.pi / 2))) ⊆ radialDomain :=
  fun z hz ↦ (mem_ball_zero_iff.mp hz).trans_le (radialRadius_bounds z).1

theorem zero_mem_radialDomain : (0 : ℂ) ∈ radialDomain := by
  exact innerBall_subset_radialDomain (mem_ball_self (Real.exp_pos _))

theorem radialRadius_smul {a : ℝ} (ha : 0 < a) (z : ℂ) : radialRadius (a • z) = radialRadius z := by
  have him : (a • z).im = a * z.im := Complex.smul_im _ _
  by_cases hp : 0 < z.im
  · rw [radialRadius_eq_norm_upperPoint (him.symm ▸ mul_pos ha hp),
      radialRadius_eq_norm_upperPoint hp, Complex.real_smul, Complex.arg_real_mul _ ha]
  · have hn : ¬0 < (a • z).im := by
      rw [him]; exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hp))
    simp only [radialRadius, ite_eq_right hn, ite_eq_right hp]

private theorem continuousOn_upperRadius : ContinuousOn upperRadius ({0}ᶜ : Set ℂ) := by
  have hratio : ContinuousOn (fun z : ℂ ↦ z.re / ‖z‖) ({0}ᶜ : Set ℂ) :=
    continuous_re.continuousOn.div continuous_norm.continuousOn (fun _ hz ↦ norm_ne_zero_iff.mpr hz)
  have hangle : ContinuousOn angle ({0}ᶜ : Set ℂ) := Real.continuous_arccos.comp_continuousOn hratio
  exact Real.continuous_exp.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn (hangle.mul (continuousOn_const.sub hangle))).neg

private theorem upperRadius_eq_one {z : ℂ} (hz : z ≠ 0) (him : z.im = 0) : upperRadius z = 1 := by
  have hc : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
  have hangle : angle z = z.arg := by
    unfold angle
    rw [← Complex.cos_arg hz, Real.arccos_cos (Complex.arg_nonneg_iff.mpr him.ge) (Complex.arg_le_pi _)]
  rw [upperRadius, hangle, ← hc]
  by_cases hn : 0 ≤ z.re
  · simp [Complex.arg_ofReal_of_nonneg hn]
  · simp [Complex.arg_ofReal_of_neg (lt_of_not_ge hn)]

theorem continuousOn_radialRadius : ContinuousOn radialRadius ({0}ᶜ : Set ℂ) := by
  classical
  let H : Set ℂ := {z | 0 < z.im}
  have hopen : IsOpen H := isOpen_lt continuous_const continuous_im
  change ContinuousOn (H.piecewise upperRadius (fun _ ↦ (1 : ℝ))) _
  refine ContinuousOn.piecewise ?_ (continuousOn_upperRadius.mono inter_subset_left) continuousOn_const
  intro z hz
  apply upperRadius_eq_one hz.1
  have hnot : z ∉ H := by
    intro h
    exact hz.2.2 (hopen.interior_eq.symm ▸ h)
  have hle : z.im ≤ 0 := le_of_not_gt hnot
  have hu : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun z hz ↦ show 0 ≤ z.im from le_of_lt hz) (isClosed_le continuous_const continuous_im)
  exact hle.antisymm (hu (frontier_subset_closure hz.2))

theorem isOpen_radialDomain : IsOpen radialDomain := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z = 0
  · subst z
    exact Filter.mem_of_superset (ball_mem_nhds _ (Real.exp_pos _)) innerBall_subset_radialDomain
  have hr := (continuousOn_radialRadius z h).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h)
  exact (continuous_norm.continuousAt.eventually_lt hr hz)

/-- The radial equality describes the entire frontier of the open candidate domain. -/
theorem frontier_radialDomain_eq_level : frontier radialDomain = {z | ‖z‖ = radialRadius z} := by
  ext z
  rw [frontier, isOpen_radialDomain.interior_eq]
  constructor
  · rintro ⟨hz, hnot⟩
    have hn : radialRadius z ≤ ‖z‖ := le_of_not_gt hnot
    have hz₀ : z ≠ 0 := fun h ↦ hnot (h.symm ▸ zero_mem_radialDomain)
    have hc := (continuousOn_radialRadius z hz₀).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz₀)
    apply le_antisymm _ hn
    by_contra! h
    have he := hc.eventually_lt continuous_norm.continuousAt h
    have hmem : radialDomainᶜ ∈ 𝓝 z :=
      Filter.mem_of_superset he (fun y hy ↦ show ¬ ‖y‖ < radialRadius y from not_lt.mpr hy.le)
    exact (mem_closure_iff_nhds.mp hz _ hmem).elim fun _ ⟨ha, hb⟩ ↦ ha hb
  · intro he
    change ‖z‖ = radialRadius z at he
    refine ⟨?_, fun hz ↦ (show ‖z‖ < radialRadius z from hz).ne he⟩
    let f : ℝ → ℂ := fun r ↦ r • z
    have hone : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩
    have hcont : Continuous f := by fun_prop
    have hs : f '' (Ioo (0 : ℝ) 1) ⊆ radialDomain := by
      rintro _ ⟨r, hr, rfl⟩
      change ‖r • z‖ < radialRadius (r • z)
      rw [radialRadius_smul hr.1, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, he]
      exact mul_lt_of_lt_one_left (radialRadius_pos _) hr.2
    have hcl := image_closure_subset_closure_image hcont (s := Ioo (0 : ℝ) 1) ⟨1, hone, rfl⟩
    simpa [f] using closure_mono hs hcl

/-- The outer frontier is the union of the two prescribed open arcs and their endpoints. -/
theorem frontier_radialDomain :
    frontier radialDomain = ({1,-1} ∪ MarkedRealAxis.curvedEdge ∪ lowerEdge : Set ℂ) := by
  rw [frontier_radialDomain_eq_level]
  ext z
  change (‖z‖ = radialRadius z) ↔ _
  constructor
  · intro hz
    rcases lt_trichotomy z.im 0 with hn | hreal | hp
    · right
      have hr : radialRadius z = 1 := by rw [radialRadius, ite_eq_right (not_lt.mpr hn.le)]
      refine ⟨-z.arg, ⟨neg_pos.mpr (Complex.arg_neg_iff.mpr hn), by linarith [z.neg_pi_lt_arg]⟩, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, hr, Complex.ofReal_one, one_mul] at h; simpa using h.symm
    · left
      left
      have hr : radialRadius z = 1 := by simp [radialRadius, hreal]
      have hc : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hreal])
      have ha : |z.re| = 1 := by
        have h := hz.trans hr
        rwa [← hc, Complex.norm_real, Real.norm_eq_abs] at h
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h | h
      · have h1 : z = (1 : ℂ) := hc.symm.trans (by exact_mod_cast h)
        rw [h1]; exact mem_insert _ _
      · have h1 : z = (-1 : ℂ) := hc.symm.trans (by exact_mod_cast h)
        exact mem_insert_of_mem _ (mem_singleton_iff.mpr h1)
    · left
      right
      have hθ₀ : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le)
        (Ne.symm fun h ↦ hp.ne' (Complex.arg_eq_zero_iff.mp h).2)
      have hθ₁ : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
      refine ⟨z.arg, ⟨hθ₀,hθ₁⟩, ?_⟩
      change z = upperPoint z.arg
      rw [radialRadius_eq_norm_upperPoint hp, norm_upperPoint] at hz
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
      rw [hz, upperPoint]
  · intro hz
    rcases hz with (hz | hz) | hz
    · simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> simp [radialRadius]
    · obtain ⟨θ, hθ, rfl⟩ := hz
      change ‖upperPoint θ‖ = radialRadius (upperPoint θ)
      have him : 0 < (upperPoint θ).im := by
        simp only [upperPoint, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_im, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_one,
          sub_zero, Real.exp_zero, one_mul]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      have ha : (upperPoint θ).arg = θ := by
        rw [upperPoint, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I, toIocMod_eq_self]
        constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
      rw [radialRadius_eq_norm_upperPoint him, ha]
    · obtain ⟨θ, hθ, rfl⟩ := hz
      have hi : (Complex.exp ((-(θ : ℂ)) * I)).im ≤ 0 := by
        simp only [Complex.exp_im, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.neg_im, Complex.ofReal_im, neg_zero,
          Complex.I_im, mul_one, sub_zero, Complex.mul_im, add_zero,
          Real.exp_zero, one_mul, Real.sin_neg]
        exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
      change ‖Complex.exp ((-(θ : ℂ)) * I)‖ = radialRadius (Complex.exp ((-(θ : ℂ)) * I))
      rw [radialRadius, ite_eq_right (not_lt.mpr hi)]; simp [Complex.norm_exp, Complex.mul_re]

end BelgianChocolate.SlitBoundaryGeometry
