import Goldberg.Cover
import Goldberg.Radii
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp

/-! Reduction of attainment to closedness of the small marked locus. -/
noncomputable section
namespace Goldberg
open Set Metric
open scoped ComplexConjugate

abbrev Marks := ℂ × ℂ × ℂ

def locus : Set Marks :=
  {p | ∃ f, Triple f p.1 p.2.1 p.2.2 ∧ radius f ≤ 0.0255}

def cost (p : Marks) : ℝ :=
  max (max ‖p.1‖ ‖p.2.1‖) ‖p.2.2‖ - (1/25 : ℝ) * delta p.1 p.2.1 ^ 2

theorem Triple.cost_eq {a b s : ℂ} {f : ℂ → ℂ} (ht : Triple f a b s) :
    cost (a,b,s) = penalty f a b := by
  simp only [cost, penalty, ht.radius_eq]

theorem locus_compact (hc : IsClosed locus) : IsCompact locus := by
  apply (isCompact_closedBall (0 : Marks) 1).of_isClosed_subset hc
  rintro ⟨a,b,s⟩ ⟨f,ht,hr⟩
  change Triple f a b s at ht
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
  have h := radius_le_one ht.admissible
  rw [ht.radius_eq] at h
  exact max_le (le_trans (le_max_left ..) (max_le_iff.mp h).1)
    (max_le (le_trans (le_max_right ..) (max_le_iff.mp h).1) (max_le_iff.mp h).2)

theorem cost_continuous : ContinuousOn cost locus := by
  have hn : ∀ p ∈ locus, 1 - conj p.1 * p.2.1 ≠ 0 := by
    rintro p ⟨f,h,_⟩ he
    have ha := mem_disk.mp h.at_a.1
    have hb := mem_disk.mp h.at_b.1
    have hh : ‖conj p.1 * p.2.1‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)).trans_lt (by rwa [one_mul])
    rw [← sub_eq_zero.mp he, norm_one] at hh
    exact lt_irrefl _ hh
  have ha : Continuous (fun p : Marks => max (max ‖p.1‖ ‖p.2.1‖) ‖p.2.2‖) :=
    (continuous_fst.norm.max continuous_snd.fst.norm).max continuous_snd.snd.norm
  have hb : Continuous (fun p : Marks => p.1 - p.2.1) := continuous_fst.sub continuous_snd.fst
  have hd : Continuous (fun p : Marks => 1 - conj p.1 * p.2.1) := by fun_prop
  exact ha.continuousOn.sub (continuousOn_const.mul
    ((hb.continuousOn.div hd.continuousOn hn).norm.pow 2))

theorem minimum_exists {μ : ℝ} {h : ℂ → ℂ} (hc : Canonical μ h) (hu : μ < 0.0253)
    (hclosed : IsClosed locus) :
    ∃ f a b s, Triple f a b s ∧ radius f ≤ 0.0255 ∧
      ∀ g x y z, Triple g x y z → penalty f a b ≤ penalty g x y := by
  let p : Marks := (-(μ:ℂ),-(μ:ℂ),(μ:ℂ))
  have hp : p ∈ locus := ⟨h,hc.data,by rw [hc.radius_eq]; linarith⟩
  obtain ⟨⟨a,b,s⟩,⟨f,ht,hr⟩,hmin⟩ :=
    (locus_compact hclosed).exists_isMinOn ⟨p,hp⟩ cost_continuous
  change Triple f a b s at ht
  have hlow : penalty f a b ≤ μ := by
    have h0 : cost (a,b,s) ≤ cost p := hmin hp
    rw [ht.cost_eq,show cost p = _ from hc.data.cost_eq,penalty_self,hc.radius_eq] at h0
    exact h0
  refine ⟨f,a,b,s,ht,hr,?_⟩
  intro g x y z hg
  by_cases he : penalty g x y ≤ 0.0253
  · rw [← ht.cost_eq,← hg.cost_eq]
    exact hmin (show (x,y,z) ∈ locus from ⟨g,hg,(hg.localize he).le⟩)
  · linarith
end Goldberg
