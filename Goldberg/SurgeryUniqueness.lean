import Goldberg.SurgeryEvaluation
import Mathlib.Analysis.Fourier.AddCircle

/-! A single circle inside the overlap recovers every normalized
Laurent coefficient by Fourier integration. No choice of an inverse
to the trace map enters the argument. -/
noncomputable section
namespace Goldberg.Surgery
open AddCircle MeasureTheory Metric

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {c : ℂ} {ρ s r : ℝ}

def traceCircle (c : ℂ) (s : ℝ) (t : AddCircle (1:ℝ)) : ℂ :=
  c + (s : ℂ) * fourier 1 t

theorem traceCircle_mem (hp : 0 < ρ) (hs : ρ < s) (ht : s < r) (hr : ‖c‖ + r < 1)
    (t : AddCircle (1:ℝ)) : traceCircle c s t ∈ overlap c ρ r := by
  have h : ‖traceCircle c s t - c‖ = s := by
    rw [traceCircle,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hp.trans hs).le, fourier_one,Circle.norm_coe,mul_one]
  refine ⟨⟨mem_disk.mpr ?_,?_⟩,?_⟩
  · linarith [norm_le_norm_sub_add (traceCircle c s t) c]
  · rwa [mem_closedBall,dist_eq_norm,h,not_le]
  · rwa [mem_ball,dist_eq_norm,h]

theorem mode_traceCircle (c : ℂ) (ρ r s : ℝ) (t : AddCircle (1:ℝ)) (i : ℤ) :
    mode c ρ r (traceCircle c s t) i =
      fourier i t * mode c ρ r (c+s) i := by
  rw [mode,mode,traceCircle,add_sub_cancel_left,add_sub_cancel_left,mul_zpow,
    fourier_one,fourier_apply,toCircle_zsmul,Circle.coe_zpow]
  ring

theorem seqRead_fourier (hp : 0 < ρ) (hs : ρ < s) (ht : s < r) (hr : ‖c‖ + r < 1)
    (x : Seq1) :
    fourierCoeff (fun t : AddCircle (1:ℝ) => seqRead c ρ r (traceCircle c s t) x) =
      fun i : ℤ => x i * mode c ρ r (c+s) i := by
  apply fourierCoeff_eq_of_hasSum
  intro t
  refine (seqRead_hasSum hp (traceCircle_mem hp hs ht hr t) x).congr_fun ?_
  intro i
  rw [mode_traceCircle,smul_eq_mul]
  ring

theorem seqRead_unique_circle (hp : 0 < ρ) (hs : ρ < s) (ht : s < r)
    (hr : ‖c‖ + r < 1) (x y : Seq1)
    (he : ∀ t : AddCircle (1:ℝ), seqRead c ρ r (traceCircle c s t) x =
      seqRead c ρ r (traceCircle c s t) y) : x = y := by
  have hx := seqRead_fourier hp hs ht hr x
  have hy := seqRead_fourier hp hs ht hr y
  rw [funext he] at hx
  apply Subtype.ext
  funext i
  have hn : mode c ρ r (c+s) i ≠ 0 := by
    rw [mode,add_sub_cancel_left]
    apply div_ne_zero (zpow_ne_zero i (Complex.ofReal_ne_zero.mpr (hp.trans hs).ne'))
    apply zpow_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    split
    · exact ((hp.trans hs).trans ht).ne'
    · exact hp.ne'
  exact mul_right_cancel₀ hn (congrFun (hx.symm.trans hy) i)

theorem seqRead_unique (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1) (x y : Seq1)
    (he : ∀ w ∈ overlap c ρ r, seqRead c ρ r w x = seqRead c ρ r w y) : x = y := by
  obtain ⟨s,hs,ht⟩ := exists_between hρ
  exact seqRead_unique_circle hp hs ht hr x y fun t =>
    he _ (traceCircle_mem hp hs ht hr t)

end Goldberg.Surgery

#print axioms Goldberg.Surgery.seqRead_unique
