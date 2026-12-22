import Goldberg.Covering.CandidateSides
import Goldberg.Covering.CandidateDomain

/-! Reflection across the imaginary axis agrees with the deck side
pairings on all four open walls. The walls have no common endpoint in ℍ. -/
noncomputable section
open Set UpperHalfPlane ModularGroup
open scoped ComplexConjugate
namespace Goldberg.Candidate

def cross (b : Bool) (z : ℍ) : ℍ := if b then z else S • z

theorem cross_cross (b : Bool) (z : ℍ) : cross b (cross b z) = z := by
  cases b
  · exact inv_inv _
  · rfl

theorem cross_injective (b : Bool) : Function.Injective (cross b) :=
  Function.LeftInverse.injective (cross_cross b)

theorem cross_re (b : Bool) (z : ℍ) : (cross b z).re = axis b z := by
  cases b <;> rfl

theorem cross_im (b : Bool) (k : ℤ) (z : ℍ) :
    (cross b ((side b)^k • z)).im = (cross b z).im := by
  cases b
  · change (S • ((side false)^k • z)).im = (S • z).im
    rw [side_false,inv_inv,im_T_zpow_smul]
  · exact height_after_shift _ _

@[simp] theorem mirror_mirror (z : ℍ) : J • (J • z) = z := by
  rw [← mul_smul, ← sq,J_sq,one_smul]

@[simp] theorem mirror_re (z : ℍ) : (J • z).re = -z.re := by
  rw [← coe_re, coe_J_smul,Complex.neg_re, Complex.conj_re,coe_re]

@[simp] theorem mirror_im (z : ℍ) : (J • z).im = z.im := by
  rw [← coe_im, coe_J_smul,Complex.neg_im,Complex.conj_im,neg_neg,coe_im]

theorem mirror_fixed {z : ℍ} (hz : z.re = 0) : J • z = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [coe_re,mirror_re,coe_re,hz,neg_zero]
  · rw [coe_im,mirror_im,coe_im]

theorem cross_mirror (b : Bool) (z : ℍ) : cross b (J • z) = J • cross b z := by
  cases b
  · change S • (J • z) = J • (S • z)
    apply UpperHalfPlane.ext
    rw [coe_J_smul, modular_S_smul, modular_S_smul,coe_mk,coe_mk,coe_J_smul]
    simp
  · rfl

theorem axis_mirror (b : Bool) (z : ℍ) : axis b (J • z) = -axis b z := by
  rw [← cross_re,cross_mirror,mirror_re,cross_re]

theorem mirror_region {z : ℍ} (hz : z ∈ region) : J • z ∈ region := by
  intro b
  rw [axis_mirror,abs_neg]
  exact hz b

theorem mirror_inner {z : ℍ} (hz : z ∈ inner) : J • z ∈ inner := by
  intro b
  rw [axis_mirror,abs_neg]
  exact hz b

theorem shift_mirror {b : Bool} {z : ℍ} {k : ℤ} (h : axis b z = -width b * (k:ℝ)) :
    (side b)^k • z = J • z := by
  apply cross_injective b
  rw [cross_mirror]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [coe_re,coe_re,cross_re,axis_shift,mirror_re,cross_re,h]
    ring
  · rw [coe_im,coe_im,cross_im,mirror_im]

theorem shift_positive {b : Bool} {z : ℍ} (hz : axis b z = -width b) : side b • z = J • z := by
  simpa only [zpow_one] using shift_mirror (b := b) (z := z) (k := 1) (by simpa using hz)

theorem shift_negative {b : Bool} {z : ℍ} (hz : axis b z = width b) : (side b)⁻¹ • z = J • z := by
  simpa only [zpow_neg_one] using shift_mirror (b := b) (z := z) (k := -1) (by simpa using hz)

theorem wall_region {b : Bool} {z : ℍ} (h : |axis b z| = width b) : z ∈ region := by
  intro a
  rcases show a = b ∨ a = !b by cases a <;> cases b <;> decide with rfl | rfl
  · exact h.le
  · exact (other_strict h.ge).le

theorem wall_exists {z : ℍ} (hz : z ∈ region) (hi : z ∉ inner) :
    ∃ b, |axis b z| = width b := by
  by_contra! hn
  exact hi (fun b => lt_of_le_of_ne (hz b) (hn b))

theorem mirror_orbit {z : ℍ} (hz : z ∈ region) (hi : z ∉ inner) :
    quotientChart H₂ (J • z) = quotientChart H₂ z := by
  obtain ⟨b,hb⟩ := wall_exists hz hi
  rcases (abs_eq (width_pos b).le).mp hb with he | he
  · rw [← shift_negative he]
    exact (chartCover H₂).map_smul (⟨_,H₂.inv_mem (side_mem b)⟩ : H₂)
  · rw [← shift_positive he]
    exact (chartCover H₂).map_smul (⟨_,side_mem b⟩ : H₂)

theorem paired_or_identical {z w : ℍ} (hz : z ∈ region) (hw : w ∈ region)
    (he : quotientChart H₂ w = quotientChart H₂ z) :
    w = z ∨ (w = J • z ∧ z ∉ inner) := by
  obtain ⟨g,rfl⟩ := (chartCover H₂).apply_eq_iff_mem_orbit.mp he
  change g.val • z = z ∨ (g.val • z = J • z ∧ _)
  rcases pairing g.property hz hw with h | ⟨b,⟨h,hx⟩ | ⟨h,hx⟩⟩
  · left; rw [h,one_smul]
  · right; rw [h]; exact ⟨shift_positive hx,fun hi => (abs_lt.mp (hi b)).1.ne hx.symm⟩
  · right; rw [h]; exact ⟨shift_negative hx,fun hi => (abs_lt.mp (hi b)).2.ne hx⟩

end Goldberg.Candidate
