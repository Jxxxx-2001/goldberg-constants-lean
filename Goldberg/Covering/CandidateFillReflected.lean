import Goldberg.Covering.CandidateFillHalf

/-! Reflection produces a bijection modulo the side pairings. -/
noncomputable section
open Set UpperHalfPlane
open scoped Topology ComplexConjugate
namespace Goldberg.Candidate.RightChart

variable {μ : ℝ} {p : ℂ → ℂ} {z w : ℍ}
variable (hc : RightChart μ p)
include hc

theorem P_maps : MapsTo (P p) region (punctures μ) := by
  intro z hz
  rcases le_total 0 z.re with hx | hx
  · rw [P_of_right p hx]
    exact (hc.bij.mapsTo ⟨z,⟨hz,hx⟩,rfl⟩).1
  · rw [hc.P_of_left hz hx]
    exact conj_mem (hc.bij.mapsTo ⟨J • z,⟨mirror_region hz,by simpa using hx⟩,rfl⟩).1

theorem P_onto : SurjOn (P p) region (punctures μ) := by
  have hu (u : ℂ) (hu : u ∈ punctures μ) (h : 0 ≤ u.im) :
      ∃ z ∈ region, P p z = u := by
    obtain ⟨_,⟨z,⟨hz,hx⟩,rfl⟩,he⟩ := hc.bij.surjOn ⟨hu,h⟩
    exact ⟨z,hz,(P_of_right p hx).trans he⟩
  intro u hu'
  rcases le_total 0 u.im with h|h
  · exact hu u hu' h
  · obtain ⟨z,hz,he⟩ := hu _ (conj_mem hu') (by simpa using h)
    exact ⟨J • z,mirror_region hz,by simp [hc.P_mirror hz,he]⟩

private theorem P_inj_right (hz : z ∈ region) (hw : w ∈ region)
    (hx : 0 ≤ z.re) (hy : 0 ≤ w.re) (he : P p z = P p w) : z = w := by
  rw [P_of_right p hx,P_of_right p hy] at he
  exact UpperHalfPlane.ext (hc.bij.injOn ⟨z,⟨hz,hx⟩,rfl⟩ ⟨w,⟨hw,hy⟩,rfl⟩ he)

private theorem P_mixed (hz : z ∈ region) (hw : w ∈ region)
    (hx : 0 ≤ z.re) (hy : w.re ≤ 0) (he : P p z = P p w) :
    quotientChart H₂ z = quotientChart H₂ w := by
  have hm := mirror_region hw
  have hm' : 0 ≤ (J • w).re := by simpa using hy
  have hz' := hc.P_im hz hx
  have hw' := hc.P_im hm hm'
  rw [hc.P_mirror hw,Complex.conj_im] at hw'
  rw [he] at hz'
  have hr : (P p w).im = 0 := le_antisymm (by linarith) hz'
  have hzw : z = J • w := hc.P_inj_right hz hm hx hm' (by
    rw [hc.P_mirror hw,Complex.conj_eq_iff_im.mpr hr,he])
  subst z
  by_cases hi : w ∈ inner
  · have hw0 : w.re = 0 := by
      by_contra hn
      have hp := hc.P_im_pos (mirror_inner hi) (by rw [mirror_re]; exact neg_pos.mpr (lt_of_le_of_ne hy hn))
      rw [hc.P_mirror hw,Complex.conj_im,hr,neg_zero] at hp
      exact lt_irrefl _ hp
    rw [mirror_fixed hw0]
  · exact mirror_orbit hw hi

theorem P_inj (hz : z ∈ region) (hw : w ∈ region) (he : P p z = P p w) :
    quotientChart H₂ z = quotientChart H₂ w := by
  rcases le_total 0 z.re with hx | hx <;> rcases le_total 0 w.re with hy | hy
  · exact congrArg _ (hc.P_inj_right hz hw hx hy he)
  · exact hc.P_mixed hz hw hx hy he
  · exact (hc.P_mixed hw hz hy hx he.symm).symm
  · have hzw := hc.P_inj_right (mirror_region hz) (mirror_region hw)
      (by simpa using hx) (by simpa using hy) (by rw [hc.P_mirror hz,hc.P_mirror hw,he])
    have e : z = w := by simpa using congrArg (fun x : ℍ => J • x) hzw
    rw [e]

theorem P_cell : CellChart μ (P p) where
  wall _ hz hi := hc.P_wall hz hi
  maps := hc.P_maps
  onto := hc.P_onto
  inj _ hz _ hw he := hc.P_inj hz hw he

end Goldberg.Candidate.RightChart
