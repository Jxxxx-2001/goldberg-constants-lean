import Goldberg.Covering.CandidateFillCorners
import Goldberg.Covering.CandidateFillInterval
import Goldberg.Covering.CandidateRightBij

/-! The normalized chart has all boundary values required in the
one-sided harmonic comparison. -/
noncomputable section
namespace Goldberg.Barrier.NormalizedLens
open Set Complex

variable {g : ℂ → ℂ} (hg : NormalizedLens lensMark g)
include hg

theorem norm_base {z : ℂ} (hz : z ∈ closedUpperQ) :
    ‖g (compactify z)‖ = 1 ↔ z.im = 0 := by
  rw [← compactify_base hz]
  refine ⟨hg.base_full (compactify_closed.mapsTo hz).1,?_⟩
  rintro ⟨hi,hx⟩
  have he : ((compactify z).re:ℂ) = compactify z := by apply Complex.ext <;> simp [hi]
  simpa only [he] using hg.base_norm hx

theorem marked : MarkedChart |(g 1).re| (g ∘ compactify) where
  continuous := hg.cont.comp
    (fun _ hz => (compactify_holo hz.1.2.1.1).continuousAt.continuousWithinAt)
    (fun _ hz => (compactify_closed.mapsTo hz).1)
  analytic z hz := by
    have ha := hg.holo.analyticAt (lens_jordan.isOpen.mem_nhds (compactify_open.mapsTo hz))
    exact ha.comp (compactify_holo hz.1.1.1.le)
  upper z hz hi := by
    rcases hi.eq_or_lt with h|h
    · exact hg.real_upper hz h.symm
    · exact (hg.interior.mapsTo (compactify_open.mapsTo (show z ∈ upperQ from ⟨hz,h⟩))).1
  base _ hz hi := (hg.norm_base ⟨Q_subset hz,hi.ge⟩).mpr hi
  center := by rw [Function.comp_apply,compactify_center,hg.mark]
  axis _ hz hx := by
    have h := compactify_closed.mapsTo hz
    exact hg.cap_inside h.1 h.2 ((compactify_axis hz).mpr hx)
  outer z hz ho := by
    have hw := (compactify_closed.mapsTo hz).1
    have hi : (g (compactify z)).im = 0 := by
      by_cases him : z.im = 0
      · exact hg.corner_real hz ho him
      · exact (hg.outside_base (outer_frontier hz ho)
          (fun h => him ((compactify_base hz).mp h))).1
    have hn : normSq (compactify z) ≠ 1 :=
      fun h => outer_nonzero ho ((compactify_axis hz).mp h)
    exact ⟨hi,hg.cap_outside hw hi hn,
      (abs_re_le_norm _).trans (closed_bounds (hg.closed.mapsTo hw)).2⟩

/-- A single normalized lens map gives both the two-sided quotient chart
input and the boundary data needed for the explicit radius estimate. -/
theorem right : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ Candidate.RightChart μ (g ∘ compactify) :=
  ⟨_,hg.cap_pos.1,hg.cap_pos.2,hg.marked,hg.right_bij hg.cusp_image (fun _ hz => hg.norm_base hz)⟩

end Goldberg.Barrier.NormalizedLens
