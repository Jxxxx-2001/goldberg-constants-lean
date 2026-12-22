import Goldberg.Covering.CandidateBase
import Goldberg.Covering.BarrierRealCompact
import Goldberg.Covering.CandidateFillBase

/-! Identify the two finite corners and their boundary markings. -/
noncomputable section
namespace Goldberg.Barrier
open Set Complex

theorem compactify_two : compactify 2 = (lensMark:ℂ) := by
  norm_num [compactify,lensMark,rootTwo]

theorem compactify_neg {z : ℂ} (hz : z ∈ closedUpperQ) :
    compactify (tau z) = -compactify z := by
  have hx := hz.1.2.1.1
  have hl := compactify_ne_neg_one hx hz.1.1
  have hr := compactify_ne_one hx
  have he := tau_uncompact hl hr
  rw [uncompact_compactify hx] at he
  rw [he,compactify_uncompact (by rw [Ne,neg_eq_iff_eq_neg]; exact hl)]

theorem corner_iff {z : ℂ} (hz : z ∈ closedUpperQ) (hi : z.im = 0) :
    |(compactify z).re| = lensMark ↔ z.re = 2 ∨ (tau z).re = 2 := by
  have hc := ((compactify_base hz).mpr hi).1
  have ht : (tau z).im = 0 := by norm_num [tau,div_im,hi]
  have he (w : ℂ) (hw : 0 ≤ w.re) (hw' : w.im = 0) :
      compactify w = (lensMark:ℂ) ↔ w.re = 2 := by
    rw [← compactify_two]
    constructor
    · intro h
      have hh : w = 2 := compactify_inj hw (by norm_num : 0 ≤ (2:ℂ).re) h
      simp [hh]
    · intro h
      have hh : w = 2 := by apply Complex.ext <;> simp [h,hw']
      rw [hh]
  rw [← he _ hz.1.2.1.1 hi,← he _ hz.1.2.2.1 ht,compactify_neg hz]
  rw [abs_eq lensMark_pos.le]
  simp [Complex.ext_iff,hc,neg_eq_iff_eq_neg]

theorem outer_nonzero {z : ℂ}
    (ho : z.re = 2 ∨ (tau z).re = 2) : z.re ≠ 0 := by
  intro h
  rcases ho with ho|ho
  · linarith
  · norm_num [tau,div_re,h] at ho

theorem outer_frontier {z : ℂ} (hz : z ∈ closedUpperQ)
    (ho : z.re = 2 ∨ (tau z).re = 2) : compactify z ∈ frontier lens := by
  refine ⟨(compactify_closed.mapsTo hz).1,fun h => ?_⟩
  obtain ⟨w,hw,he⟩ := compactify_open.surjOn (interior_subset h)
  have h' := compactify_closed.injOn (show w ∈ closedUpperQ from
    ⟨Q_subset hw.1,(show 0 < w.im from hw.2).le⟩) hz he
  subst w
  exact ho.elim hw.1.1.2.ne hw.1.2.2.ne

namespace NormalizedLens

variable {g : ℂ → ℂ} (hg : NormalizedLens lensMark g)
include hg

theorem real_upper {z : ℂ} (hz : z ∈ Q) (hi : z.im = 0) :
    0 < (g (compactify z)).im := by
  have hc : z ∈ closedUpperQ := ⟨Q_subset hz,hi.ge⟩
  obtain ⟨him,hre⟩ := (compactify_base hc).mpr hi
  have hlt : |(compactify z).re| < lensMark :=
    lt_of_le_of_ne hre (fun h => ((corner_iff hc hi).mp h).elim hz.1.2.ne hz.2.2.ne)
  have he : ((compactify z).re:ℂ) = compactify z := by apply Complex.ext <;> simp [him]
  simpa only [he] using (hg.base_open hlt).1

theorem corner_real {z : ℂ} (hz : z ∈ closedUpperQ)
    (ho : z.re = 2 ∨ (tau z).re = 2) (hi : z.im = 0) :
    (g (compactify z)).im = 0 := by
  have he := (corner_iff hz hi).mpr ho
  have him := ((compactify_base hz).mpr hi).1
  have hw : compactify z = (lensMark:ℂ) ∨ compactify z = ((-lensMark:ℝ):ℂ) := by
    rcases (abs_eq lensMark_pos.le).mp he with h|h
    · left; apply Complex.ext <;> simp [h,him]
    · right; apply Complex.ext <;> simp [h,him]
  rcases hw with h|h <;> rcases hg.ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rw [h] <;> simp only [h₁,h₂,one_im,neg_im,neg_zero]

end NormalizedLens
end Goldberg.Barrier
