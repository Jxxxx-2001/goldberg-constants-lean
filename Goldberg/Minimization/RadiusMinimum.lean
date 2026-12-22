import Goldberg.Covering.CandidateExistence
import Goldberg.Minimization.ClosedLocus
import Goldberg.Monodromy.OuterLiftChart
import Goldberg.Monodromy.OuterLiftExtend
import Goldberg.Monodromy.OuterLift
import Goldberg.DerivativeBounds.ModeSumLift
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Goldberg.DerivativeBounds.NodeDerivative
import Goldberg.Monodromy.OuterLiftSum
import Goldberg.Monodromy.OuterLiftProfiles
import Goldberg.Monodromy.OuterLiftPeripheral

noncomputable section
namespace Goldberg
open Set

theorem candidate_upper : A₂ ≤ μ₂ := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  exact hc.upper

theorem radius_minimum_triple :
    ∃ f a b s, Triple f a b s ∧ radius f ≤ μ₂ ∧
      ∀ g x y z, Triple g x y z → radius f ≤ radius g := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  have hu := μ₂_lt_cutoff
  let p : Marks := (-(μ₂:ℂ),-(μ₂:ℂ),(μ₂:ℂ))
  have hp : p ∈ locus := ⟨h,hc.data,by rw [hc.radius_eq]; linarith⟩
  let R : Marks → ℝ := fun t => max (max ‖t.1‖ ‖t.2.1‖) ‖t.2.2‖
  have he {f : ℂ → ℂ} {a b s : ℂ} (ht : Triple f a b s) :
      R (a,b,s) = radius f := ht.radius_eq.symm
  have hd : Continuous R :=
    (continuous_fst.norm.max continuous_snd.fst.norm).max continuous_snd.snd.norm
  obtain ⟨⟨a,b,s⟩,⟨f,ht,_⟩,hm⟩ :=
    compact_marked_locus.exists_isMinOn ⟨p,hp⟩ hd.continuousOn
  change Triple f a b s at ht
  have hl : radius f ≤ μ₂ := by
    have hv : R (a,b,s) ≤ R p := hm hp
    rw [he ht,show R p = radius h from he hc.data,hc.radius_eq] at hv
    exact hv
  refine ⟨f,a,b,s,ht,hl,?_⟩
  intro g x y z hg
  by_cases hr : radius g ≤ 0.0255
  · rw [← he ht,← he hg]
    exact hm (show (x,y,z) ∈ locus from ⟨g,hg,hr⟩)
  · linarith

end Goldberg
