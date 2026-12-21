import Goldberg.SurgeryTraceData

/-! Laurent monomials normalized on the two boundary circles. -/
noncomputable section
namespace Goldberg.Surgery
open Metric

def mode (c : ℂ) (ρ r : ℝ) (w : ℂ) (i : ℤ) : ℂ :=
  (w-c)^i / ((↑(if 0 ≤ i then r else ρ):ℂ)^i)

theorem mode_nat (c : ℂ) (ρ r : ℝ) (w : ℂ) (n : ℕ) :
    mode c ρ r w n = ((w-c)/r)^n := by
  simp only [mode,Int.natCast_nonneg,ite_true,zpow_natCast,div_pow]

@[simp] theorem mode_zero (c : ℂ) (ρ r : ℝ) (w : ℂ) : mode c ρ r w 0 = 1 := by
  simp [mode]

@[simp] theorem mode_one (c : ℂ) (ρ r : ℝ) (w : ℂ) : mode c ρ r w 1 = (w-c)/r := by
  simp [mode]

theorem mode_neg (c : ℂ) (ρ r : ℝ) (w : ℂ) (n : ℕ) :
    mode c ρ r w (-(n:ℤ)) = ((ρ:ℂ)/(w-c))^n := by
  cases n with
  | zero => simp
  | succ n =>
    have h : ¬0 ≤ -((n+1:ℕ):ℤ) := by omega
    rw [mode,ite_eq_right h,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_div_inv,div_pow]

theorem mode_neg_succ (c : ℂ) (ρ r : ℝ) (w : ℂ) (n : ℕ) :
    mode c ρ r w (-((n:ℤ)+1)) = ((ρ:ℂ)/(w-c))^(n+1) := by
  rw [← Nat.cast_add_one,mode_neg]

@[simp] theorem mode_neg_one (c : ℂ) (ρ r : ℝ) (w : ℂ) :
    mode c ρ r w (-1) = (ρ:ℂ)/(w-c) := by
  simpa only [Nat.cast_one,pow_one] using mode_neg c ρ r w 1

variable {c w : ℂ} {ρ r : ℝ}

theorem overlap_norm (hw : w ∈ overlap c ρ r) : ρ < ‖w-c‖ ∧ ‖w-c‖ < r := by
  rw [← dist_eq_norm]
  exact ⟨lt_of_not_ge (mt mem_closedBall.mpr hw.1.2),mem_ball.mp hw.2⟩

theorem mode_norm_closed (hp : 0 < ρ) (h₁ : ρ ≤ ‖w-c‖) (h₂ : ‖w-c‖ ≤ r) (i : ℤ) :
    ‖mode c ρ r w i‖ ≤ 1 := by
  have hw := hp.trans_le h₁
  have hr := hw.trans_le h₂
  cases i with
  | ofNat n =>
    change ‖mode c ρ r w (n:ℤ)‖ ≤ 1
    rw [mode_nat,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_le_one hr).mpr h₂
  | negSucc n =>
    change ‖mode c ρ r w (-((n:ℤ)+1))‖ ≤ 1
    rw [mode_neg_succ,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (div_le_one hw).mpr h₁

theorem mode_norm (hp : 0 < ρ) (hw : w ∈ overlap c ρ r) (i : ℤ) :
    ‖mode c ρ r w i‖ ≤ 1 :=
  mode_norm_closed hp (overlap_norm hw).1.le (overlap_norm hw).2.le i

end Goldberg.Surgery
