import Goldberg.DerivativeBounds.ModeSumSide
import Goldberg.DerivativeBounds.CoreRealStatement

/-! From an annulus presentation and a real certificate row to a uniform
logarithmic derivative bound on a closed disk. -/
noncomputable section
namespace Goldberg.Annular
open Metric Set Filter
open scoped Topology

def outerLog (n : ℕ) (L Φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  (n : ℂ) * L w + Φ (w * Complex.exp (L w))

theorem analytic_outerLog {L Φ : ℂ → ℂ} {r t J : ℝ} (n : ℕ) (hrt : r < t) (ht : t < 1)
    (hL : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → DifferentiableAt ℂ L z)
    (hG : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1)
    (hp : ∀ w : ℂ, ‖w‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ w) :
    AnalyticOnNhd ℂ (outerLog n L Φ) (sphere 0 t) := by
  let A : Set ℂ := {z | ‖z‖ ∈ Ioo r 1}
  have ho : IsOpen A := isOpen_Ioo.preimage continuous_norm
  have hd : DifferentiableOn ℂ (outerLog n L Φ) A := by
    intro z hz
    have h := hL z hz
    have hg : DifferentiableAt ℂ (fun w ↦ w * Complex.exp (L w)) z :=
      differentiableAt_id.mul h.cexp
    exact ((h.const_mul (n:ℂ)).add ((hp _ (hG _ hz)).comp z hg)).differentiableWithinAt
  intro w hw
  apply hd.analyticAt (ho.mem_nhds _)
  change ‖w‖ ∈ Ioo r 1
  rw [mem_sphere_zero_iff_norm.mp hw]
  exact ⟨hrt,ht⟩

theorem eq_outerLog {f L Φ : ℂ → ℂ} {r t : ℝ} {n : ℕ} (hrt : r < t) (ht : t < 1)
    (he : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 →
      f z = (z * Complex.exp (L z)) ^ n * Complex.exp (Φ (z * Complex.exp (L z))))
    (w : ℂ) (hw : w ∈ sphere (0:ℂ) t) :
    f =ᶠ[𝓝 w] fun v ↦ v^n * Complex.exp (outerLog n L Φ v) := by
  have h : ‖w‖ ∈ Ioo r 1 := by rw [mem_sphere_zero_iff_norm.mp hw]; exact ⟨hrt,ht⟩
  filter_upwards [(continuous_norm.continuousAt (x := w)).eventually (isOpen_Ioo.mem_nhds h)] with z hz
  rw [he z hz,outerLog,mul_pow,Complex.exp_add,Complex.exp_nat_mul,mul_assoc]

theorem apply_row {f g L Φ : ℂ → ℂ} {r R U t J C a b c d goal : ℝ}
    {n N D : ℕ} {x : Fin n → ℂ}
    (hj : 0 < J)
    (hL : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → DifferentiableAt ℂ L z)
    (hG : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → ‖z * Complex.exp (L z)‖ ∈ Ioo J 1)
    (hp : ∀ w : ℂ, ‖w‖ ∈ Ioo J 1 → DifferentiableAt ℂ Φ w)
    (he : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 →
      f z = (z * Complex.exp (L z)) ^ n * Complex.exp (Φ (z * Complex.exp (L z))))
    (henv : Envelope Φ J U C a b c d)
    (hN : 2 ≤ N)
    (hrow : Cert.RowEstimate r R U t C n a b c d goal N D (Real.log (r/J)) (xi L t))
    (hf : Critical.Factored f g x) (hx : ∀ i, ‖x i‖ ≤ r)
    (hg : AnalyticOnNhd ℂ g disk)
    (z : ℂ) (hz : ‖z‖ ≤ R) : ‖deriv g z‖ < goal := by
  obtain ⟨P,S,E,up,un,hr,hR,hU,ht₀,hC,_,_,_,hup,hun,hrR,hRt,ht,hzp,hzn,
    hP,hS,hE,hup',hun',hgoal⟩ := hrow
  have hrt : r < t := by linarith
  have hzt : ‖z‖ < t/2 := by linarith
  have h : LiftControl L r J t P S E := ⟨hr,hj,hrt,ht,hL,hG,hP,hS,hE⟩
  have hpos : ∀ j : ℕ, 0 < j → ‖phiCoeff Φ J true j‖ ≤ amplitude C U a b j :=
    fun j h' ↦ (henv j h').1
  have hneg : ∀ j : ℕ, 0 < j → ‖phiCoeff Φ J false j‖ ≤ amplitude C U c d j :=
    fun j h' ↦ (henv j h').2
  have hbp := (base_pos L ht₀ J).trans_le hup'
  have hbn := (base_neg L ht₀ hj hr).trans_le hun'
  have hsp := h.side_control hU hC hup hzp hpos hbp
  have hsn := h.side_control hU hC hun hzn hneg hbn
  let A := Modes.blocks (h.signedMode Φ true) hsp.summable_mass
  let B := Modes.blocks (h.signedMode Φ false) hsn.summable_mass
  let q := circularLaurentCoeff Φ (Real.sqrt J) 0
  let X := (h.series.scale n).pair (((Modes.constant q).pair A).pair B)
  have heval (w : ℂ) (hw : w ∈ sphere (0:ℂ) t) :
      outerLog n L Φ w = X.eval (w/(t:ℂ)) := by
    have hw' := mem_sphere_zero_iff_norm.mp hw
    have hu : ‖w/(t:ℂ)‖ = 1 := by
      rw [norm_div,hw',Complex.norm_real,Real.norm_of_nonneg ht₀.le,div_self ht₀.ne']
    have hw0 : (t:ℂ)*(w/(t:ℂ)) = w :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht₀.ne')
    have hwA : ‖w‖ ∈ Ioo r 1 := by rw [hw']; exact ⟨hrt,ht⟩
    rw [outerLog,laurent_pair hj hp (hG _ hwA)]
    dsimp only [X,A,B,q]
    simp only [Modes.eval_pair _ _ hu,Modes.eval_scale,h.eval_series hu,hw0,
      Modes.eval_constant,Modes.eval_blocks _ _ hu,h.eval_signedMode _ _ _ hu,directional,
      ite_true,Bool.false_eq_true,ite_false]
  have hder := X.dproj_eq_deriv hf (fun i ↦ (hx i).trans_lt hrt) ht (by linarith : ‖z‖ < t)
    (hg.mono (closedBall_subset_ball ht)) (analytic_outerLog n hrt ht hL hG hp)
    (eq_outerLog hrt ht he) heval
  have hl := h.dproj_series_le (n:ℂ) hz hRt
  rw [Complex.norm_natCast] at hl
  have ha := h.side_bound N D hN hz hRt hsp hpos hbp
  have hb := h.side_bound N D hN hz hRt hsn hneg hbn
  apply lt_of_le_of_lt _ hgoal
  rw [← hder]
  dsimp only [X]
  rw [Modes.dproj_pair _ _ ht₀ hzt,Modes.dproj_pair _ _ ht₀ hzt,
    Modes.dproj_pair _ _ ht₀ hzt,Modes.dproj_constant,zero_add,← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hl ha)) hb)

end Goldberg.Annular
