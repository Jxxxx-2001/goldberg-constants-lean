import Goldberg.Definitions.Cover
import Goldberg.Minimization.Radii
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp

noncomputable section
namespace Goldberg
open Set Metric
open scoped ComplexConjugate

abbrev Marks := ℂ × ℂ × ℂ

def locus : Set Marks :=
  {p | ∃ f, Triple f p.1 p.2.1 p.2.2 ∧ radius f ≤ 0.0255}

theorem locus_compact (hc : IsClosed locus) : IsCompact locus := by
  apply (isCompact_closedBall (0 : Marks) 1).of_isClosed_subset hc
  rintro ⟨a,b,s⟩ ⟨f,ht,hr⟩
  change Triple f a b s at ht
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
  have h := radius_le_one ht.admissible
  rw [ht.radius_eq] at h
  exact max_le (le_trans (le_max_left ..) (max_le_iff.mp h).1)
    (max_le (le_trans (le_max_right ..) (max_le_iff.mp h).1) (max_le_iff.mp h).2)

end Goldberg
