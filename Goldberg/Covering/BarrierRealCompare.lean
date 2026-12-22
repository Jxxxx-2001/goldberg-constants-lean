import Goldberg.Covering.BarrierRealCenter
import Goldberg.Covering.BarrierRealDomain

/-! A comparison on Q, now using the rational certificate on the entire
vertical boundary and not just at a finite set of test points. -/
noncomputable section
namespace Goldberg.Barrier
open Complex InnerProductSpace Set

def poleBudget (l : List (ℚ × ℚ)) : ℝ :=
  (l.map (fun q => 2 * |(q.2:ℝ)|)).sum

private theorem denom_bounds {z : ℂ} {p : ℝ} (hz : z.re ∈ Icc 0 2) (hp : 3 ≤ p) :
    1 ≤ ‖(p:ℂ) - z‖ ∧ 1 ≤ ‖(p:ℂ) + z‖ := by
  constructor
  · apply le_trans _ (Complex.re_le_norm _)
    rw [sub_re, ofReal_re]
    linarith [hz.2]
  · apply le_trans _ (Complex.re_le_norm _)
    rw [add_re, ofReal_re]
    linarith [hz.1]

private theorem reg_estimate {z : ℂ} (hz : z.re ∈ Icc 0 2) (l : List (ℚ × ℚ))
    (hp : ∀ q ∈ l, (3:ℝ) ≤ q.1) :
    AnalyticAt ℂ (reg l) z ∧ ‖reg l z‖ ≤ poleBudget l := by
  induction l with
  | nil =>
    simp only [reg, poleBudget, List.map_nil, List.sum_nil, norm_zero]
    exact ⟨analyticAt_const,le_rfl⟩
  | cons q l ih =>
    obtain ⟨hl,hL⟩ := ih (fun p h => hp p (by simp [h]))
    obtain ⟨h₁,h₂⟩ := denom_bounds hz (hp q (by simp))
    have h₃ : ((q.1:ℝ):ℂ) - z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h₁)
    have h₄ : ((q.1:ℝ):ℂ) + z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h₂)
    have hA : AnalyticAt ℂ (pair q.1) z :=
      (((analyticAt_const (v := ((q.1:ℝ):ℂ))).sub analyticAt_id).inv h₃).sub
        (((analyticAt_const (v := ((q.1:ℝ):ℂ))).add analyticAt_id).inv h₄)
    refine ⟨((analyticAt_const (v := ((q.2:ℝ):ℂ))).mul hA).add hl,?_⟩
    have hq : ‖pair q.1 z‖ ≤ 2 := by
      apply le_trans (norm_sub_le _ _)
      rw [norm_inv,norm_inv]
      linarith [inv_le_one_of_one_le₀ h₁, inv_le_one_of_one_le₀ h₂]
    change ‖atom q z + reg l z‖ ≤ 2 * |(q.2:ℝ)| + poleBudget l
    refine (norm_add_le _ _).trans (add_le_add ?_ hL)
    rw [atom,norm_mul,norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

private theorem H_control {z : ℂ} (hz : z.re ∈ Icc 0 2) :
    AnalyticAt ℂ H z ∧ (H z).re ≤ 2 * |(b:ℝ)| + poleBudget poles := by
  obtain ⟨ha,hn⟩ := reg_estimate hz poles all_poles
  refine ⟨((analyticAt_const (v := ((b:ℝ):ℂ))).mul analyticAt_id).add ha,?_⟩
  rw [H,add_re,re_ofReal_mul,mul_comm (2:ℝ)]
  exact add_le_add (mul_le_mul (le_abs_self _) hz.2 hz.1 (abs_nonneg _))
    ((re_le_norm _).trans hn)

theorem V_control {z : ℂ} (hz : z ∈ walls) : HarmonicAt V z ∧
    V z ≤ 2 * (2 * |(b:ℝ)| + poleBudget poles) := by
  obtain ⟨h₁,h₁'⟩ := H_control hz.2.1
  obtain ⟨h₂,h₂'⟩ := H_control hz.2.2
  refine ⟨(h₁.add (h₂.comp (tau_analytic hz.1))).harmonicAt_re,?_⟩
  rw [V,add_re,two_mul]
  exact add_le_add h₁' h₂'

theorem rootTwo_mem : rootTwo ∈ Q := by
  have h : rootTwo.re ∈ Ioo 0 2 := by
    rw [rootTwo,ofReal_re]
    exact ⟨by positivity, (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  exact ⟨h,by rwa [rootTwo_tau]⟩

/-- Dirichlet data on the two reciprocal arcs and the imaginary axis.
No convergence rate at either exceptional end is required. -/
structure MeasureData (U : ℂ → ℝ) : Prop where
  cont : ContinuousOn U walls
  harmonic : HarmonicOnNhd U Q
  nonneg : ∀ z ∈ walls, 0 ≤ U z
  upper : U rootTwo ≤ 1
  right : ∀ z ∈ walls, z.re = 2 → U z = 1
  circle : ∀ z ∈ walls, (tau z).re = 2 → U z = 1

theorem MeasureData.dominates {U : ℂ → ℝ} (h : MeasureData U) :
    ∀ z ∈ Q, V z ≤ U z := by
  have hc : ContinuousOn V walls := fun _ hz =>
    (V_control hz).1.1.continuousAt.continuousWithinAt
  have hh : HarmonicOnNhd V Q := fun _ hz => (V_control (Q_subset hz)).1
  have hb : ∀ z ∈ walls, z ∉ Q → V z - U z ≤ 0 := by
    intro z hz hn
    apply sub_nonpos.mpr
    have hor : z.re = 0 ∨ z.re = 2 ∨ (tau z).re = 0 ∨ (tau z).re = 2 := by
      by_contra! hne
      exact hn ⟨⟨lt_of_le_of_ne hz.2.1.1 hne.1.symm, lt_of_le_of_ne hz.2.1.2 hne.2.1⟩,
        ⟨lt_of_le_of_ne hz.2.2.1 hne.2.2.1.symm, lt_of_le_of_ne hz.2.2.2 hne.2.2.2⟩⟩
    rcases hor with e | e | e | e
    · rw [V_axis e]
      exact h.nonneg z hz
    · rw [h.right z hz e]
      exact (V_right e).le
    · rw [← V_tau z,V_axis e]
      exact h.nonneg z hz
    · rw [h.circle z hz e,← V_tau z]
      exact (V_right e).le
  intro z hz
  apply sub_nonpos.mp
  exact comparison_Q (hc.sub h.cont) (hh.sub h.harmonic)
    (fun w hw => sub_le_self _ (h.nonneg w hw) |>.trans (V_control hw).2) hb z hz

theorem MeasureData.center {U : ℂ → ℝ} (h : MeasureData U) :
    Real.sqrt 2 * centerFactor ≤ U rootTwo := by
  rw [← V_center]
  exact h.dominates rootTwo rootTwo_mem

theorem MeasureData.cutoff {U : ℂ → ℝ} (h : MeasureData U) :
    Real.tan (Real.pi / 4 * (1 - U rootTwo)) < 0.0253 :=
  certified_cutoff h.center h.upper
end Goldberg.Barrier
