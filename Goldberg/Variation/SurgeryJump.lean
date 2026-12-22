import Goldberg.Variation.SurgeryJumpRead
import Goldberg.Variation.SurgeryJumpColumns
import Goldberg.Variation.SurgeryMonomial
import Goldberg.Variation.SurgeryOuterSeries

/-! The reflected extension on weighted Laurent coefficients. The coordinate
and its reflected ratio act as bounded operators. The negative Fourier
projection is used only in the last subtraction. -/
noncomputable section
namespace Goldberg.Surgery
open Complex
open scoped ComplexConjugate

variable {c : ℂ} {ρ r : ℝ}

theorem exists_reflection (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (e : ℂ → Seq1 →L[ℂ] ℂ)
    (he : ∀ w ∈ overlap c ρ r, ∀ i, e w (basis1 i) = mode c ρ r w i)
    (M : Seq1 →L[ℂ] Seq1 →L[ℂ] Seq1) (hM : ‖M‖ ≤ 1)
    (hm : ∀ w ∈ overlap c ρ r, ∀ x y, e w (M x y) = e w x * e w y) :
    ∃ L : Seq1 →L[ℝ] Seq1, ‖L‖ ≤ 1 ∧ ∀ w ∈ overlap c ρ r, ∀ x,
      e w (L x) = reflectedValue c ρ (fun n => neg1 n x) w := by
  let _ : Nontrivial Seq1 := ⟨⟨basis1 0,0,norm_ne_zero_iff.mp ((norm_basis1 0).trans_ne one_ne_zero)⟩⟩
  let z := c • basis1 0 + (r:ℂ) • basis1 1
  let D := M z
  have hv : 0 < r := hp.trans hρ
  have hc : ‖c‖ < 1 := by linarith
  have hz : ‖z‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_basis1,norm_basis1,norm_real,Real.norm_of_nonneg hv.le,
      mul_one,mul_one]
    exact hr.le
  have hd : ‖D‖ ≤ 1 :=
    (M.le_opNorm z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hM)
  have hf : ∀ n, ‖reflectionColumn c ρ D (basis1 0) n‖ ≤ 1 :=
    reflectionColumn_le hp (by linarith) hd (norm_basis1 0).le
  refine ⟨conjugateLift _ hf,conjugateLift_norm _ hf,?_⟩
  intro w hw x
  have hw' : ‖w‖ ≤ 1 := (mem_disk.mp hw.1.1).le
  have h0 : e w (basis1 0) = 1 := (he w hw 0).trans (mode_zero ..)
  have hez : e w z = w := by
    rw [show z = c • basis1 0 + (r:ℂ) • basis1 1 from rfl,map_add,map_smul,map_smul,
      h0,he w hw 1,mode_one,smul_eq_mul,smul_eq_mul,mul_one,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr hv.ne'),add_sub_cancel]
  have heD (v : Seq1) : e w (D v) = w * e w v := by
    change e w (M z v) = _
    rw [hm w hw,hez]
  rw [conjugateLift_eval,reflectedValue,reflect_conj_series,negativeSeries,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [reflectionColumn_read hc hd hw' (e w) heD h0]
  ring

theorem exists_jump (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (e : ℂ → Seq1 →L[ℂ] ℂ)
    (he : ∀ w ∈ overlap c ρ r, ∀ i, e w (basis1 i) = mode c ρ r w i)
    (M : Seq1 →L[ℂ] Seq1 →L[ℂ] Seq1) (hM : ‖M‖ ≤ 1)
    (hm : ∀ w ∈ overlap c ρ r, ∀ x y, e w (M x y) = e w x * e w y)
    (P : Seq1 →L[ℝ] Seq1)
    (hP : ∀ w ∈ overlap c ρ r, ∀ x, e w (P x) = negativeSeries (fun n => neg1 n x) (ρ/(w-c))) :
    ∃ O : Seq1 →L[ℝ] Seq1, ∀ w ∈ overlap c ρ r, ∀ x,
      e w (O x) = outerSeries c ρ (fun n => neg1 n x) w := by
  obtain ⟨L,_,hL⟩ := exists_reflection hp hρ hr e he M hM hm
  refine ⟨-P + L,?_⟩
  intro w hw x
  change e w (-P x + L x) = _
  rw [map_add,map_neg,hP w hw,hL w hw,outerSeries]

end Goldberg.Surgery
