import Goldberg.Covering.CandidateCell
import Goldberg.Covering.BarrierRealChart

/-! Convert a marked bijection of the closed right half-cell into the
reflection data used for the quotient cell. -/
noncomputable section
open Set UpperHalfPlane
open scoped Topology ComplexConjugate
namespace Goldberg.Candidate

structure RightChart (μ : ℝ) (p : ℂ → ℂ) : Prop where
  h : Barrier.MarkedChart μ p
  bij : BijOn p (((↑) : ℍ → ℂ) '' {z : ℍ | z ∈ region ∧ 0 ≤ z.re})
    {w : ℂ | w ∈ punctures μ ∧ 0 ≤ w.im}

namespace RightChart

variable {μ : ℝ} {p : ℂ → ℂ} {z : ℍ}

theorem tau_re (z : ℍ) :
    (Barrier.tau z).re = 2 * z.re / Complex.normSq (z:ℂ) := by
  norm_num [Barrier.tau,Complex.div_re]

theorem closed_mem (hz : z ∈ region) (hx : 0 ≤ z.re) : (z:ℂ) ∈ Barrier.closedUpperQ := by
  obtain ⟨h₁,h₂⟩ := mem_region.mp hz
  rw [abs_of_nonneg hx] at h₁ h₂
  refine ⟨⟨(show (z : ℂ) ≠ 0 from fun e => by
    have ht := z.im_pos
    rw [← coe_im,e,Complex.zero_im] at ht
    exact lt_irrefl _ ht),⟨hx,h₁⟩,?_⟩,z.im_pos.le⟩
  rw [tau_re]
  exact ⟨div_nonneg (by positivity) z.normSq_pos.le,(div_le_iff₀ z.normSq_pos).mpr (by linarith)⟩

theorem open_mem (hz : z ∈ inner) (hx : 0 < z.re) : (z:ℂ) ∈ Barrier.upperQ := by
  obtain ⟨h₁,h₂⟩ := mem_inner.mp hz
  rw [abs_of_pos hx] at h₁ h₂
  refine ⟨⟨⟨hx,h₁⟩,?_⟩,z.im_pos⟩
  rw [tau_re]
  exact ⟨div_pos (by positivity) z.normSq_pos,(div_lt_iff₀ z.normSq_pos).mpr (by linarith)⟩

theorem wall_mem (hz : z ∈ region) (hx : 0 ≤ z.re) (hi : z ∉ inner) :
    (z:ℂ).re = 2 ∨ (Barrier.tau z).re = 2 := by
  obtain ⟨h₁,h₂⟩ := mem_region.mp hz
  rw [abs_of_nonneg hx] at h₁ h₂
  rw [coe_re,tau_re,div_eq_iff z.normSq_pos.ne']
  contrapose! hi
  rw [mem_inner,abs_of_nonneg hx]
  exact ⟨lt_of_le_of_ne h₁ hi.1,lt_of_le_of_ne h₂ (fun e => hi.2 (by rw [e]))⟩

def P (p : ℂ → ℂ) (z : ℍ) : ℂ := if 0 ≤ z.re then p z else conj (p (J • z : ℍ))

theorem P_of_right (p : ℂ → ℂ) (hx : 0 ≤ z.re) : P p z = p z := by simp [P,hx]

theorem conj_mem {w : ℂ} (hw : w ∈ punctures μ) : conj w ∈ punctures μ := by
  refine ⟨mem_disk.mpr (by simpa using mem_disk.mp hw.1),?_⟩
  intro h
  apply hw.2
  simp only [mem_insert_iff,mem_singleton_iff] at h ⊢
  rcases h with h | h
  · left
    simpa using congrArg (conj : ℂ → ℂ) h
  · right
    simpa using congrArg (conj : ℂ → ℂ) h

variable (hc : RightChart μ p)
include hc

theorem P_on_axis (hz : z ∈ region) (he : z.re = 0) :
    conj (p z) = p z :=
  Complex.conj_eq_iff_im.mpr (hc.h.axis z (closed_mem hz he.ge) he).1

theorem P_mirror (hz : z ∈ region) : P p (J • z : ℍ) = conj (P p z) := by
  rcases lt_trichotomy z.re 0 with h|h|h
  · simp [P,h.le,h.not_ge]
  · rw [mirror_fixed h,P_of_right p h.ge,hc.P_on_axis hz h]
  · simp [P,h.le,h.not_ge]

theorem P_of_left (hz : z ∈ region) (hx : z.re ≤ 0) :
    P p z = conj (p (J • z : ℍ)) := by
  have hm := hc.P_mirror (mirror_region hz)
  rw [mirror_mirror,P_of_right (z := J • z) p (by simpa using hx)] at hm
  exact hm

theorem P_im (hz : z ∈ region) (hx : 0 ≤ z.re) : 0 ≤ (P p z).im := by
  rw [P_of_right _ hx]
  exact (hc.bij.mapsTo ⟨z,⟨hz,hx⟩,rfl⟩).2

theorem P_im_pos (hz : z ∈ inner) (hx : 0 < z.re) : 0 < (P p z).im := by
  rw [P_of_right _ hx.le]
  exact hc.h.upper _ (open_mem hz hx).1 z.im_pos.le

theorem P_wall (hz : z ∈ region) (hi : z ∉ inner) : P p (J • z : ℍ) = P p z := by
  have hr (w : ℍ) (hw : w ∈ region) (hn : w ∉ inner) (hx : 0 ≤ w.re) :
      P p (J • w) = P p w := by
    rw [hc.P_mirror hw,P_of_right _ hx,Complex.conj_eq_iff_im]
    exact (hc.h.outer _ (closed_mem hw hx) (wall_mem hw hx hn)).1
  rcases le_total 0 z.re with hx | hx
  · exact hr z hz hi hx
  · have hn : J • z ∉ inner := fun h => hi (by simpa using mirror_inner h)
    simpa using (hr _ (mirror_region hz) hn (by simpa)).symm

end RightChart
end Goldberg.Candidate
