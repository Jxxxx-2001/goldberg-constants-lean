import Goldberg.Variation.SurgeryOperatorCalculus
import Goldberg.Variation.SurgeryFiniteModes
import Goldberg.Variation.SurgeryProduct
import Goldberg.Variation.SurgeryJump
import Goldberg.Variation.SurgeryUniqueness

/-! Realization of the traces used in holomorphic surgery. The multiplication
and all its analytic substitutions are constructed on the same sequence space.
No algebra of traces is assumed. -/
noncomputable section
namespace Goldberg.Surgery
open Metric

variable {c : ℂ} {ρ r R : ℝ}

theorem trace_realization (hp : 0 < ρ) (hρ : ρ < r) (hr : r < R) (hR : ‖c‖ + R < 1) :
    ∃ T : TraceSpace Seq1 c ρ r, T.Multipliers ∧ T.Compositions (ball c R) := by
  let _ : Nontrivial Seq1 := ⟨⟨basis1 0,0,norm_ne_zero_iff.mp ((norm_basis1 0).trans_ne one_ne_zero)⟩⟩
  have hc : ‖c‖ + r < 1 := by linarith
  obtain ⟨e,he⟩ := seqRead_eval_complex (c := c) (r := r) hp
  have hb (w : ℂ) (hw : w ∈ overlap c ρ r) (i : ℤ) :
      e w (basis1 i) = mode c ρ r w i := (he w hw _).trans (seqRead_basis1 ..)
  have hm (w : ℂ) (hw : w ∈ overlap c ρ r) (x y : Seq1) :
      e w (M hp hρ x y) = e w x * e w y := M_eval_complex hp hρ hw (e := e w) (hb w hw) x y
  obtain ⟨P,hP⟩ := negative_projection e hb
  obtain ⟨O,hO⟩ := exists_jump hp hρ hc e hb (M hp hρ) (M_norm hp hρ) hm P hP
  obtain ⟨T,_,hT,hn⟩ := traceSpace_of_laurent (A := neg1) (B := pos1) hp hρ hc
    neg1_sum pos1_sum (fun x => (neg1_pos1_eq x).le) quadratic_trace (pole_trace ρ)
    (seqRead_unique hp hρ hc) O (fun w hw x => (he w hw _).symm.trans (hO w hw x))
  have ht (w : ℂ) (hw : w ∈ overlap c ρ r) (x : Seq1) :
      T.e w x = e w x := (hT w hw x).trans (he w hw x).symm
  have hu (w : ℂ) (hw : w ∈ overlap c ρ r) : e w (basis1 0) = 1 := by
    rw [hb w hw,mode_zero]
  have hz : T.z - c • basis1 0 = (r:ℂ) • basis1 1 := by
    apply T.sep
    intro w hw
    rw [ht w hw,ht w hw,map_sub,← ht w hw T.z,T.coord w hw,map_smul,map_smul,
      hu w hw,hb w hw,mode_one,smul_eq_mul,smul_eq_mul,mul_one,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp.trans hρ).ne')]
  have hz' : ‖T.z - c • basis1 0‖ < R := by
    rw [hz,norm_smul,norm_basis1,mul_one,Complex.norm_real,Real.norm_of_nonneg (hp.trans hρ).le]
    exact hr
  have hn' (w : ℂ) (hw : w ∈ overlap c ρ r) (x : Seq1) : ‖e w x‖ ≤ ‖x‖ := by
    rw [← ht w hw]
    exact hn w hw x
  refine ⟨T,?_,T.operator_compositions (M hp hρ) (M_norm hp hρ) _ hz' e ht hu hn' hm⟩
  intro x
  refine ⟨(M hp hρ x).restrictScalars ℝ,fun y w hw => ?_⟩
  rw [ht w hw,ht w hw,ht w hw]
  exact hm w hw x y

theorem traceConstruction : TraceConstruction := by
  intro f c R hf _ hR h1 hd
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  obtain ⟨ρ,hp,hρ⟩ := exists_between hr
  obtain ⟨T,hm,hV⟩ := trace_realization hp hρ hr' h1
  have hsub : ball c R ⊆ disk := by
    intro w hw
    apply mem_disk.mpr
    rw [mem_ball,dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w c]
  have hU : T.Compositions disk := fun g hg => hV g (hg.mono hsub)
  exact ⟨ρ,r,hp,hρ,hr',Seq1,inferInstance,inferInstance,inferInstance,T,
    T.substitutions hm hU hV hp hρ hr' h1 hf hd⟩

theorem seamConstruction : SeamConstruction := TraceConstruction.seam traceConstruction

theorem localSurgery : LocalSurgery := SeamConstruction.surgery seamConstruction

end Goldberg.Surgery
