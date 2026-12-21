import Goldberg.CandidateExistence
import Goldberg.ClosedLocus
import Goldberg.OuterLiftComplete

/-! Minimization for the unpenalized problem. This argument uses neither
two-puncture rigidity nor variation of a critical point. -/
noncomputable section
namespace Goldberg
open Set

theorem candidate_upper : A₂ ≤ μ₂ := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  exact hc.upper

theorem penalized_attained :
    ∃ f a b s, Triple f a b s ∧ radius f ≤ 0.0255 ∧ Minimizes f a b := by
  obtain ⟨h,hc⟩ := canonical_μ₂
  exact exists_minimizer hc μ₂_lt_cutoff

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

theorem small_admissible (h3 : BoundsThree) {f : ℂ → ℂ}
    (hf : Admissible f) (hr : radius f ≤ 0.0255) :
    (∃ a b s, Triple f a b s) ∨ (∃ a b s, Triple (swap f) a b s) := by
  obtain ⟨A,B,h,ha,hb,hn⟩ := hf
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact Or.inr (small_triple Outer.outer_trace h3 h.reverse ha hl (by rwa [radius_swap]))
  · exact Or.inl (small_triple Outer.outer_trace h3 h hb hl hr)

theorem attained_of_three (h3 : BoundsThree) :
    ∃ f a b s, Triple f a b s ∧ radius f = A₂ := by
  obtain ⟨f,a,b,s,hf,hu,hm⟩ := radius_minimum_triple
  have hmem : radius f ∈ radii := ⟨f,hf.admissible,rfl⟩
  have hb : BddBelow radii := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact radius_nonneg _
  refine ⟨f,a,b,s,hf,le_antisymm (le_csInf ⟨_,hmem⟩ ?_) (csInf_le hb hmem)⟩
  rintro _ ⟨g,hg,rfl⟩
  by_cases hr : radius g ≤ 0.0255
  · rcases small_admissible h3 hg hr with ⟨x,y,z,h⟩ | ⟨x,y,z,h⟩
    · exact hm g x y z h
    · simpa only [radius_swap] using hm _ x y z h
  · linarith [μ₂_lt_cutoff]

end Goldberg
