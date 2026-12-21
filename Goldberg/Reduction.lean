import Goldberg.Coalescence
import Goldberg.Profile
/-! Conditional reduction of the original infimum, all equality cases and the
strict quantitative estimate. -/
noncomputable section
namespace Goldberg
open Set

/-- The target for the project. This definition contains no auxiliary proof hypotheses. -/
structure Conclusion (μ : ℝ) (h : ℂ → ℂ) : Prop where
  canonical : Canonical μ h
  cutoff : μ < 0.0253
  value : A₂ = μ
  intrinsic : μ₂ = μ
  equality : ∀ f, Admissible f → μ ≤ radius f ∧ (radius f = μ ↔ ExtremalForm f h)
  separation : ∀ f a b s, Triple f a b s →
    μ + (1/25 : ℝ) * delta a b ^ 2 ≤ radius f ∧
    (a ≠ b → μ + (1/25 : ℝ) * delta a b ^ 2 < radius f)

def GoldbergConjecture : Prop := ∃ μ h, Conclusion μ h

variable {μ : ℝ} {h f : ℂ → ℂ}

theorem oriented (hc : Canonical μ h) (hu : μ < 0.0253) (hi : Inclusion hc)
    (hw : OuterTrace) (h3 : BoundsThree) (h2 : BoundsSplit)
    (hv : LocalSurgery) (hl : IsClosed locus)
    {A B : Multiset ℂ} (hd : Data f A B) (hn : 0 < B.card) (hm : B.card < A.card) :
    μ ≤ radius f ∧ (radius f = μ → Rotated f h) := by
  by_cases hr : radius f ≤ 0.0255
  · obtain ⟨a,b,s,ht⟩ := small_triple hw h3 hd hn hm hr
    exact triple_rigidity hc hu hi h2 hv hl ht
  · exact ⟨by linarith, fun he => by exfalso; linarith⟩

theorem extremals (hc : Canonical μ h) (hu : μ < 0.0253) (hi : Inclusion hc)
    (hw : OuterTrace) (h3 : BoundsThree) (h2 : BoundsSplit)
    (hv : LocalSurgery) (hl : IsClosed locus) (hf : Admissible f) :
    μ ≤ radius f ∧ (radius f = μ ↔ ExtremalForm f h) := by
  have rev : ExtremalForm f h → radius f = μ :=
    fun he => he.radius.trans hc.radius_eq
  obtain ⟨A,B,hd,ha,hb,hne⟩ := hf
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := oriented hc hu hi hw h3 h2 hv hl hd.reverse ha hlt
    rw [radius_swap] at hs
    exact ⟨hs.1,fun e => Or.inr (hs.2 e),rev⟩
  · have hs := oriented hc hu hi hw h3 h2 hv hl hd hb hgt
    exact ⟨hs.1,fun e => Or.inl (hs.2 e),rev⟩

theorem reduction (hc : Canonical μ h) (hu : μ < 0.0253) (hi : Inclusion hc)
    (hw : OuterTrace) (h3 : BoundsThree) (h2 : BoundsSplit)
    (hv : LocalSurgery) (hl : IsClosed locus) : Conclusion μ h := by
  have hmin : μ ≤ A₂ := by
    apply le_csInf (show radii.Nonempty from ⟨μ,h,hc.admissible,hc.radius_eq⟩)
    rintro _ ⟨f,hf,rfl⟩
    exact (extremals hc hu hi hw h3 h2 hv hl hf).1
  have hmem : μ ∈ candidateRadii := ⟨h,hc⟩
  have hbd : BddBelow candidateRadii := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,hg⟩
    exact hg.pos.le
  exact ⟨hc,hu,le_antisymm hc.upper hmin,
    le_antisymm (csInf_le hbd hmem) (hmin.trans (A₂_le_μ₂ ⟨μ,hmem⟩)),
    fun _ hf => extremals hc hu hi hw h3 h2 hv hl hf,
    fun _ _ _ _ ht => quantitative hc hu hi h2 hv hl ht⟩

/-- Seven sufficient hypotheses for the main theorem. -/
theorem goldberg_of_inputs
    (candidate : ∃ μ h, Canonical μ h ∧ μ < 0.0253)
    (monodromy : ∀ {μ h}, (hc : Canonical μ h) → μ < 0.0253 → Inclusion hc)
    (trace : OuterTrace) (three : BoundsThree) (split : BoundsSplit)
    (surgery : LocalSurgery) (limits : IsClosed locus) : GoldbergConjecture := by
  obtain ⟨μ,h,hc,hu⟩ := candidate
  exact ⟨μ,h,reduction hc hu (monodromy hc hu) trace three split surgery limits⟩

theorem Conclusion.swapped (H : Conclusion μ h) {a b s : ℂ} (hf : Data f {s} {a,b}) :
    μ + (1/25 : ℝ) * delta a b ^ 2 ≤ radius f ∧
    (a ≠ b → μ + (1/25 : ℝ) * delta a b ^ 2 < radius f) := by
  simpa only [radius_swap] using H.separation (swap f) a b s hf.reverse

end Goldberg
