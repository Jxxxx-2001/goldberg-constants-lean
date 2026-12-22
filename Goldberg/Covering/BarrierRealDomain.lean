import Goldberg.Covering.BarrierRealBoundary
import Goldberg.Covering.BarrierRealMaximum
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! The geometry of the comparison domain, including the two unbounded ends.
The harmonic polynomial correction in the two reciprocal charts grows at
both ends and avoids boundary assumptions at zero and infinity. -/
noncomputable section
namespace Goldberg.Barrier
open Complex InnerProductSpace Set Filter Metric
open scoped Topology

def Q : Set ℂ := {z | z.re ∈ Ioo 0 2 ∧ (tau z).re ∈ Ioo 0 2}
def walls : Set ℂ := {z | z ≠ 0 ∧ z.re ∈ Icc 0 2 ∧ (tau z).re ∈ Icc 0 2}

theorem Q_subset : Q ⊆ walls := by
  intro z hz
  exact ⟨fun he => by have h := hz.1.1; simp [he] at h,
    Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩

theorem tau_analytic {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ tau z :=
  (analyticAt_const (v := (2:ℂ))).div analyticAt_id hz

def truncQ (R : ℝ) := {z ∈ walls | ‖z‖ ≤ R ∧ ‖tau z‖ ≤ R}

theorem compact_truncQ (R : ℝ) : IsCompact (truncQ R) := by
  let B : Set ℂ := closedBall 0 R ∩ Complex.re ⁻¹' Icc 0 2
  have hB : IsCompact B := (isCompact_closedBall (0:ℂ) R).inter_right
    (isClosed_Icc.preimage continuous_re)
  let D : Set (ℂ × ℂ) := (B ×ˢ B) ∩ {p | p.1*p.2 = 2}
  have hD : IsCompact D := (hB.prod hB).inter_right
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  have he : truncQ R = Prod.fst '' D := by
    ext z
    constructor
    · rintro ⟨⟨hz,hx,hy⟩,ha,hb⟩
      refine ⟨(z,tau z),⟨⟨⟨mem_closedBall_zero_iff.mpr ha,hx⟩,
        ⟨mem_closedBall_zero_iff.mpr hb,hy⟩⟩,?_⟩,rfl⟩
      change z * (2/z) = 2
      field_simp
    · rintro ⟨⟨z,w⟩,⟨⟨⟨ha,hx⟩,⟨hb,hy⟩⟩,he⟩,rfl⟩
      change z*w = 2 at he
      have hz : z ≠ 0 := by intro e; simp [e] at he
      have hw : w = tau z := (eq_div_iff hz).mpr ((mul_comm _ _).trans he)
      subst w
      exact ⟨⟨hz,hx,hy⟩,mem_closedBall_zero_iff.mp ha,mem_closedBall_zero_iff.mp hb⟩
  rw [he]
  exact hD.image continuous_fst

theorem truncQ_nhds {z : ℂ} {R : ℝ} (hz : z ∈ Q)
    (hr : ‖z‖ < R) (hr' : ‖tau z‖ < R) : truncQ R ∈ 𝓝 z := by
  have hn := (Q_subset hz).1
  have ht := (tau_analytic hn).continuousAt
  filter_upwards [eventually_ne_nhds hn,
    continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hz.1),
    (continuous_re.continuousAt.comp ht).eventually (isOpen_Ioo.mem_nhds hz.2),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hr),
    ht.norm.eventually (gt_mem_nhds hr')] with w hn' ha hb hc hd
  exact ⟨⟨hn',Ioo_subset_Icc_self ha,Ioo_subset_Icc_self hb⟩,le_of_lt hc,le_of_lt hd⟩

def escape (z : ℂ) := 8 - z^2 - (tau z)^2

theorem escape_analytic {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ escape z :=
  ((analyticAt_const (v := (8:ℂ))).sub (analyticAt_id.pow 2)).sub
    ((tau_analytic hz).pow 2)

theorem escape_bounds {z : ℂ} (hz : z ∈ walls) :
    0 ≤ (escape z).re ∧ ‖z‖^2 ≤ (escape z).re + 4 ∧
    ‖tau z‖^2 ≤ (escape z).re + 4 := by
  have ha : z.re^2 ≤ 4 := by nlinarith [hz.2.1.1,hz.2.1.2]
  have hb : (tau z).re^2 ≤ 4 := by nlinarith [hz.2.2.1,hz.2.2.2]
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simp only [escape, sub_re, Complex.normSq_apply, sq, mul_re]
  norm_num
  constructor
  · nlinarith [sq_nonneg z.im,sq_nonneg (tau z).im]
  constructor <;> nlinarith [sq_nonneg z.im,sq_nonneg (tau z).im]

/-- Maximum principle in Q, with no hypothesis at the two exceptional ends. -/
theorem comparison_Q {F : ℂ → ℝ} (hf : ContinuousOn F walls)
    (hh : HarmonicOnNhd F Q) {C : ℝ} (hu : ∀ z ∈ walls, F z ≤ C)
    (hb : ∀ z ∈ walls, z ∉ Q → F z ≤ 0) :
    ∀ z ∈ Q, F z ≤ 0 := by
  intro z hz
  by_contra! h
  have h0 := (escape_bounds (Q_subset hz)).1
  let ε := F z / ((escape z).re + 1)
  have hε : 0 < ε := div_pos h (by linarith)
  let G := fun w : ℂ => F w - ((ε:ℂ)*escape w).re
  have hG : 0 < G z := by
    have he : ε * ((escape z).re + 1) = F z := div_mul_cancel₀ _ (by linarith)
    dsimp only [G]
    rw [re_ofReal_mul]
    linarith
  let R := max (max ‖z‖ ‖tau z‖) (|C/ε+4|+1)
  have hR : C/ε + 4 < R^2 := by
    have h₁ : |C/ε+4|+1 ≤ R := le_max_right _ _
    have h₂ : 1 ≤ R := by linarith [abs_nonneg (C/ε+4)]
    nlinarith [le_abs_self (C/ε+4)]
  have hzR : z ∈ truncQ R := ⟨Q_subset hz, le_max_of_le_left (le_max_left ..),
    le_max_of_le_left (le_max_right ..)⟩
  have hg : ∀ w ∈ walls, AnalyticAt ℂ (fun a => (ε:ℂ) * escape a) w :=
    fun _ hw => (analyticAt_const (v := (ε:ℂ))).mul (escape_analytic hw.1)
  have hc : ContinuousOn G (truncQ R) :=
    (hf.mono (show truncQ R ⊆ walls from fun _ hw => hw.1)).sub (fun w hw =>
      (continuous_re.continuousAt.comp (hg w hw.1).continuousAt).continuousWithinAt)
  apply hG.not_ge
  apply harmonic_nonpos (compact_truncQ R) hc _ z hzR
  intro w hw hp
  have e : ε*(escape w).re < F w := by
    change 0 < F w - ((ε:ℂ)*escape w).re at hp
    rwa [re_ofReal_mul,sub_pos] at hp
  have he := escape_bounds hw.1
  have hq : w ∈ Q := by
    by_contra hn
    exact (hb w hw.1 hn).not_gt ((mul_nonneg hε.le he.1).trans_lt e)
  have heR : (escape w).re + 4 < R^2 := by
    have hh' : (escape w).re < C / ε :=
      (lt_div_iff₀ hε).mpr ((mul_comm _ _).trans_lt (e.trans_le (hu w hw.1)))
    linarith
  have hhr : 0 ≤ R := (norm_nonneg _).trans hw.2.1
  exact ⟨truncQ_nhds hq (by nlinarith [he.2.1]) (by nlinarith [he.2.2]),
    (hh w hq).sub (hg w hw.1).harmonicAt_re⟩
end Goldberg.Barrier
