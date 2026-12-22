import Goldberg.Covering.CandidateFillRight
import Goldberg.Covering.CandidateGluing
import Goldberg.Covering.BarrierReal

/-! The marked right half-cell supplies both the subgroup quotient and
the quantitative upper estimate. -/
noncomputable section
namespace Goldberg.Candidate.RightChart

variable {μ : ℝ} {p : ℂ → ℂ} (h : RightChart μ p)
include h

theorem canonical (hp : 0 < μ) (h1 : μ < 1) : ∃ H, Canonical μ H := by
  obtain ⟨P,hP,hc,ha⟩ := h.cell
  exact hP.canonical hc ha hp h1

theorem candidate (hp : 0 < μ) (h1 : μ < 1) : ∃ H, Canonical μ H ∧ μ < 0.0253 := by
  obtain ⟨H,hH⟩ := h.canonical hp h1
  exact ⟨H,hH,h.h.lt_cutoff hp h1⟩

end Goldberg.Candidate.RightChart
