import Goldberg.BarrierRealMeasure
import Goldberg.BarrierRealAngle
import Goldberg.Cover

/-! The certified parameter bound for the two marked cusps. The marked
value at √2 is used only through the chart extended to the real edge. -/
namespace Goldberg
open Barrier

theorem Barrier.MarkedChart.lt_cutoff {μ : ℝ} {q : ℂ → ℂ} (h : Barrier.MarkedChart μ q)
    (hp : 0 < μ) (hm : μ < 1) : μ < 0.0253 := by
    have hu := (h.measure hp hm).cutoff
    rw [harmonicValue_fold, foldUpper_pos (show 0 ≤ rootTwo.im by simp [rootTwo]), h.center,
      center_angle hp hm, Real.tan_arctan] at hu
    exact hu

theorem candidate_of_chart
    (hex : ∃ μ h q, Canonical μ h ∧ Barrier.MarkedChart μ q) :
    ∃ μ h, Canonical μ h ∧ μ < 0.0253 := by
  obtain ⟨μ,h,q,hc,hq⟩ := hex
  exact ⟨μ,h,hc,hq.lt_cutoff hc.pos hc.lt_one⟩

end Goldberg
