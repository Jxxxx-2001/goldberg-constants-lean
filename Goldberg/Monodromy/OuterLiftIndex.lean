import Goldberg.Monodromy.OuterLiftTurns
import Goldberg.Monodromy.OuterLiftWords
import Goldberg.DerivativeBounds.CriticalFactor
import Goldberg.DerivativeBounds.CriticalIndex

/-! The two exponent sums of a lifted loop count the analytic divisors. -/
noncomputable section
namespace Goldberg.Outer
open Words Critical UpperHalfPlane Set Metric
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
set_option maxHeartbeats 700000

variable {b : Bool} {L : C(ℍ,ℂ)}

theorem LambdaLog.step (hl : LambdaLog b L) (d : Bool) (x : ℍ) :
    L (gen d • x) - L x = if b = d then period else 0 := by
  cases d
  · exact (hl.generator_steps x).2
  · exact (hl.generator_steps x).1

theorem LambdaLog.step_zpow (hl : LambdaLog b L) (d : Bool) (x : ℍ) (n : ℤ) :
    L ((gen d)^n • x) - L x = (n:ℂ) * (if b = d then period else 0) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm,zpow_add,zpow_one,mul_smul,Int.cast_add,Int.cast_one]
    rw [add_mul,one_mul,← ih,← hl.step d (gen d ^ (n:ℤ) • x)]
    abel
  | pred n ih =>
    have h := hl.step d (gen d ^ (-(n:ℤ)-1) • x)
    rw [← mul_smul] at h
    have e : gen d * gen d ^ (-(n:ℤ)-1) = gen d ^ (-(n:ℤ)) := by
      calc
        _ = gen d ^ (1:ℤ) * gen d ^ (-(n:ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [←zpow_add,show (1:ℤ) + (-(n:ℤ)-1) = -(n:ℤ) by omega]
    rw [e] at h
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul, ← ih, ← h]
    abel

theorem LambdaLog.word (hl : LambdaLog b L) (x : ℍ) (w : Runs) :
    L (wordSL w • x) - L x =
      ((if b then (runSums w).1 else (runSums w).2 : ℤ):ℂ) * period := by
  induction w with
  | nil => simp [wordSL,runSums]
  | cons r w ih =>
    rw [wordSL,mul_smul, ← sub_add_sub_cancel _ (L (wordSL w • x)) (L x),hl.step_zpow,ih]
    rcases r with ⟨d,k⟩
    cases b <;> cases d <;> simp [runSums,add_mul]

theorem mark_index {f g : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ}
    (hf : Factored f g a) (hg : AnalyticOnNhd ℂ g disk)
    {R : ℝ} (ha : ∀ i, ‖a i‖ < R) (hr : R < 1) : HasIndex f R n := by
  have hs : sphere (0:ℂ) R ⊆ disk := fun _ hz =>
    mem_disk.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hr)
  have h1 := hasIndex_prod (s := Finset.univ) (a := a) (fun i _ => ha i)
  have h2 := hasIndex_exp (hg.continuousOn.mono hs)
  have h := h1.mul h2
  rw [Finset.card_univ,Fintype.card_fin,Nat.add_zero] at h
  exact h.congr (fun z hz => (hf z (mem_disk.mp (hs hz))).symm)

theorem vertical_index {f : ℂ → ℂ} (hf : Exterior f) (w : strip)
    {F : ℂ → ℂ} {n : ℕ}
    (hcoord : ∀ z : strip, coord b (hf.map z) = F (Complex.exp z))
    (hf' : HasIndex F ‖Complex.exp w‖ n)
    {H : C(strip,ℍ)} (hH : lambdaPunctured ∘ H = hf.map) (hl : LambdaLog b L) :
    L (H (shift w)) - L (H w) = (n:ℂ) * period := by
  obtain ⟨a,ha,he⟩ := hf'
  let z (t : unitInterval) := (vertical w t : ℂ)
  have hv (t : unitInterval) : Complex.exp (z t) ∈ sphere (0:ℂ) ‖Complex.exp w‖ := by
    rw [mem_sphere_zero_iff_norm,Complex.norm_exp,Complex.norm_exp]
    simp [z,vertical,period,Complex.mul_re]
  let T (t : unitInterval) := (n:ℂ) * z t + a (Complex.exp (z t))
  have hz : Continuous z := continuous_subtype_val.comp (vertical w).continuous
  have ht : Continuous T :=
    (continuous_const.mul hz).add (ha.comp_continuous (Complex.continuous_exp.comp hz) hv)
  have hL : Continuous (fun t => L (H (vertical w t))) :=
    L.continuous.comp (H.continuous.comp (vertical w).continuous)
  have hE (t : unitInterval) :
      Complex.exp (L (H (vertical w t))) = Complex.exp (T t) := by
    have hp : lambdaPunctured (H (vertical w t)) = hf.map (vertical w t) := congrFun hH _
    rw [hl _,hp,hcoord]
    unfold T
    rw [Complex.exp_add,Complex.exp_nat_mul]
    exact he _ (hv t)
  have hd := exp_sub_const hL ht hE 1 0
  have h₀ : z 0 = w := by simp [z]
  have h₁ : z 1 = w.val + period := by simp [z,shift]
  have hper : Complex.exp (w.val + period) = Complex.exp w := Complex.exp_periodic _
  simp only [vertical_zero,vertical_one,T,h₀,h₁,hper] at hd
  linear_combination hd

end Goldberg.Outer
