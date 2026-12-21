import Goldberg.CandidateWall
import Goldberg.CandidateCell

/-! Near each wall exactly two adjacent cells suffice. Equality of the
two analytic descriptions on the wall gives equality of their germs. -/
noncomputable section
open Set UpperHalfPlane Filter Topology
namespace Goldberg.Candidate

theorem inner_of_strict {b : Bool} {z : ℍ}
    (h : |axis b z| < width b) (h' : |axis (!b) z| < width (!b)) : z ∈ inner := by
  intro a
  rcases show a = b ∨ a = !b by cases a <;> cases b <;> decide with rfl | rfl
  · exact h
  · exact h'

theorem inner_open : IsOpen inner := by
  have he : inner = ⋂ b : Bool, {z | |axis b z| < width b} := by
    ext; simp [inner]
  rw [he]
  exact isOpen_iInter_of_finite fun b => isOpen_lt (continuous_axis b).abs continuous_const

theorem wall_index {b : Bool} {z : ℍ} (hz : |axis b z| = width b) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ axis b z = -width b * (k:ℝ) := by
  rcases (abs_eq (width_pos b).le).mp hz with he | he
  · exact ⟨-1,Or.inr rfl,by simpa using he⟩
  · exact ⟨1,Or.inl rfl,by simpa using he⟩

theorem adjacent {b : Bool} {z : ℍ} {k : ℤ} (hz : |axis b z| = width b)
    (hk : k = 1 ∨ k = -1) (he : axis b z = -width b * (k:ℝ)) :
    ∀ᶠ w in 𝓝 z, axis b w ≠ axis b z → w ∈ inner ∨ (side b)^k • w ∈ inner := by
  let g := (side b)^k
  have hg : Continuous fun w : ℍ => g • w :=
    (chartCover H₂).continuous_const_smul (⟨g,side_power_mem b k⟩ : H₂)
  have hm : |axis b (g • z)| = width b := by
    rw [show g • z = J • z from shift_mirror he,axis_mirror,abs_neg,hz]
  have ho : ∀ᶠ w in 𝓝 z, |axis (!b) w| < width (!b) :=
    ((continuous_axis (!b)).abs.tendsto z).eventually (gt_mem_nhds (other_strict hz.ge))
  have ho' : ∀ᶠ w in 𝓝 z, |axis (!b) (g • w)| < width (!b) :=
    (((continuous_axis (!b)).abs.comp hg).tendsto z).eventually (gt_mem_nhds (other_strict hm.ge))
  have hd : ∀ᶠ w in 𝓝 z, |axis b w - axis b z| < width b :=
    (((continuous_axis b).sub continuous_const).abs.tendsto z).eventually
      (gt_mem_nhds (by simpa using width_pos b))
  filter_upwards [ho,ho',hd] with w hw hw' hδ hn
  obtain ⟨hl,hr⟩ := abs_lt.mp hδ
  by_cases ha : |axis b w| < width b
  · exact Or.inl (inner_of_strict ha hw)
  right
  refine inner_of_strict ?_ hw'
  rw [axis_shift,abs_lt]
  rw [abs_lt] at ha
  rcases hk with rfl | rfl <;> norm_num at he ⊢ <;> grind

namespace CellChart
variable {μ : ℝ} {P : ℍ → ℂ} (h : CellChart μ P)
variable (haP : ∀ z ∈ region, AnalyticAt ℂ (P ∘ ofComplex) (z:ℂ))
include h haP

theorem agree_near_wall {b : Bool} {k : ℤ} {z : ℍ} (hz : |axis b z| = width b)
    (he : axis b z = -width b * (k:ℝ)) :
    ∀ᶠ w in 𝓝 z, P ((side b)^k • w) = P w := by
  have hm : (side b)^k • z ∈ region := by
    rw [shift_mirror he]
    exact mirror_region (wall_region hz)
  have ha := analyticAt_deck_comp P ((side b)^k) z (haP _ hm)
  have hb := haP z (wall_region hz)
  have hh : ∀ᶠ x in 𝓝 (z:ℂ), P ((side b)^k • ofComplex x) = P (ofComplex x) := by
    apply (ha.frequently_eq_iff_eventually_eq hb).mp
    refine (wall_frequent b z).mono ?_
    intro x hx
    have hw : |axis b (ofComplex x)| = width b := by rw [hx,hz]
    rw [shift_mirror (hx.trans he)]
    exact h.wall _ (wall_region hw) (fun hi => (hi b).ne hw)
  simpa only [ofComplex_apply] using (continuous_coe.tendsto z).eventually hh

theorem extend_eventually {z : ℍ} (hz : z ∈ region) : extend P =ᶠ[𝓝 z] P := by
  by_cases hi : z ∈ inner
  · filter_upwards [inner_open.mem_nhds hi] with w hw
    exact h.extend_on_region (inner_sub hw)
  obtain ⟨b,hb⟩ := wall_exists hz hi
  obtain ⟨k,hk,he⟩ := wall_index hb
  filter_upwards [adjacent hb hk he,h.agree_near_wall haP hb he] with w hw hp
  by_cases ha : axis b w = axis b z
  · exact h.extend_on_region (wall_region (by rw [ha,hb] : |axis b w| = width b))
  rcases hw ha with hi | hi
  · exact h.extend_on_region (inner_sub hi)
  · rw [← h.extend_smul (side_power_mem b k) w,h.extend_on_region (inner_sub hi),hp]

end CellChart
end Goldberg.Candidate
