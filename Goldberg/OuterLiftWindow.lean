import Goldberg.OuterLift
import Goldberg.ModeSumLift

/-! Exceptional trace. Reuse the annulus Laurent coefficient package to
bound fluctuations at the intermediate radius 1/5. -/
noncomputable section
namespace Goldberg.Outer
open Annular Set Real
set_option maxHeartbeats 800000

theorem geom_tail {d : ℕ → ℂ} {P t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hd : ∀ n, ‖d n‖ ≤ P*t^(n+1)) : Summable d ∧ ‖∑' n, d n‖ ≤ P*t/(1-t) := by
  have h := (hasSum_geometric_of_norm_lt_one
    (show ‖t‖ < 1 by rwa [Real.norm_of_nonneg ht])).mul_left (P*t)
  have hb (n : ℕ) : ‖d n‖ ≤ P*t*t^n := (hd n).trans (by rw [pow_succ]; exact le_of_eq (by ring))
  have hn : Summable (fun n => ‖d n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb h.summable
  exact ⟨hn.of_norm,(norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb h.summable).trans
    (by rw [h.tsum_eq,div_eq_mul_inv]))⟩

theorem lift_error {L : ℂ → ℂ} {r J t P S E : ℝ} (h : LiftControl L r J t P S E)
    {z : ℂ} (hz : ‖z‖ = t) :
    ‖L z - circularLaurentCoeff L t 0‖ ≤ P*t/(1-t) + S*(r/t)/(1-r/t) := by
  let u := z / (t:ℂ)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.tpos.le,hz,
      div_self h.tpos.ne']
  let v (k : ℤ) := scaledCoeff L t k * u ^ k
  have hp (n : ℕ) : ‖v ((n:ℤ)+1)‖ ≤ P*t^(n+1) := by
    simpa only [v,norm_mul,norm_zpow,hu,one_zpow,mul_one] using h.pos_scaled n
  have hn (n : ℕ) : ‖v (-((n:ℤ)+1))‖ ≤ S*(r/t)^(n+1) := by
    simpa only [v,norm_mul,norm_zpow,hu,one_zpow,mul_one] using h.neg_scaled n
  obtain ⟨h₁,h₁'⟩ := geom_tail h.tpos.le h.ht hp
  obtain ⟨h₂,h₂'⟩ := geom_tail (div_nonneg h.hr.le h.tpos.le) ((div_lt_one h.tpos).mpr h.hrt) hn
  have he : L z = ∑' k, v k := by
    have hx := h.eval_series hu
    dsimp only [u] at hx
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.tpos.ne')] at hx
    exact hx.symm
  rw [he,tsum_of_add_one_of_neg_add_one h₁ h₂,
    show v 0 = circularLaurentCoeff L t 0 by simp [v,scaledCoeff]]
  convert (norm_add_le _ _).trans (add_le_add h₁' h₂') using 2
  abel

theorem log_slack : log (0.0255 / innerRadius 7) < 0.0842 := by
  have hj : 0 < innerRadius 7 := exp_pos _
  rw [log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hj,mul_comm]
  exact seven_cut.trans (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith [pi_lt_d4])) hj)

structure TraceLift (L : ℂ → ℂ) : Prop where
  holo : ∀ z ∈ ann, DifferentiableAt ℂ L z
  maps : ∀ z ∈ ann, ‖z * Complex.exp (L z)‖ ∈ Ioo (innerRadius 7) 1

variable {L : ℂ → ℂ}

theorem TraceLift.window (h : TraceLift L) {z : ℂ} (hz : ‖z‖ = 0.2) :
    -log (0.0255 / innerRadius 7) - 0.072 ≤ (L z).re := by
  obtain ⟨ha,hb,_⟩ := circularLiftBoundaryBounds (show 0 < (0.0255:ℝ) by norm_num)
    (by norm_num) (show (0.2:ℝ) ∈ Ioo 0.0255 1 by constructor <;> norm_num)
    (show 0 < innerRadius 7 from exp_pos _) h.holo h.maps (Nat.succ_pos 0)
  have hC : LiftControl L 0.0255 (innerRadius 7) 0.2 0.18 0.18 (exp 1) := by
    refine ⟨by norm_num, exp_pos _, by norm_num,by norm_num,h.holo,h.maps,?_,?_,?_⟩
    · unfold xi
      rw [div_le_iff₀ (by norm_num)]
      linarith [log_slack]
    · unfold xi
      rw [div_le_iff₀ (by norm_num)]
      linarith [log_slack]
    · rw [exp_le_exp]; norm_num
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (lift_error hC hz))).1
  rw [Complex.sub_re] at hl
  linarith

end Goldberg.Outer
