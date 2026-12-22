import Goldberg.Monodromy.ChordArc
import Goldberg.Monodromy.ChordAngles

/-! Cut the exterior circle at the two intersections with the perpendicular
bisector. The return path can be any common path inside the overlap. -/
noncomputable section
namespace Goldberg.Outer
open Set Real TwoPoint
open scoped unitInterval
set_option maxHeartbeats 700000

theorem sliced_circle {a s : ℂ} (hne : a ≠ s) (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255) :
    ∃ w : strip, Sliced (outsideCircle ha hs w) := by
  obtain ⟨v,hv,he⟩ := oriented_axis hne
  have ha' := abs_le.mp ((axis_bound hv a).trans ha)
  have hs' := abs_le.mp ((axis_bound hv s).trans hs)
  let θ := arccos (axis v a + axis v s)
  have hc : cos θ = axis v a + axis v s :=
    cos_arccos (by linarith) (by linarith)
  obtain ⟨w,hw⟩ := circle_coordinate ha hs hv θ
  obtain ⟨u,hl,hr⟩ := cut_angles (show θ ∈ Icc 0 π from
    ⟨arccos_nonneg _,arccos_le_pi _⟩)
  refine ⟨w,sliced_of_sides _ (mem_disk.mpr (ha.trans_lt (by norm_num)))
    (mem_disk.mpr (hs.trans_lt (by norm_num))) _ he u ?_ ?_⟩
  · intro t ht
    rw [hw]
    linarith [hl t ht]
  · intro t ht
    rw [hw]
    linarith [hr t ht]

end Goldberg.Outer
