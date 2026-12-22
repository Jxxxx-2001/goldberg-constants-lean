import Goldberg.DerivativeBounds.CoreRealExp
import Goldberg.Definitions.BandConstants

/-! The two exponential parameters have algebraic fifth powers. Only the
normalization factor itself needs an enclosure of arcosh. -/
noncomputable section
namespace Goldberg.Node
open Real

theorem root_six : 2.449489742783 ≤ √6 ∧ √6 ≤ 2.449489742784 :=
  ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
   sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩⟩

theorem exp_alpha : 9.898979485566 ≤ exp (arcosh 5) ∧ exp (arcosh 5) ≤ 9.898979485567 := by
  rw [exp_arcosh (by norm_num : (1:ℝ) ≤ 5)]
  constructor
  · rw [← sub_le_iff_le_add']
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · rw [← le_sub_iff_add_le']
    exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

private theorem eighth (x : ℝ) : exp x = exp (x/8)^8 := by
  rw [← exp_nat_mul]
  norm_num
  ring_nf

set_option maxHeartbeats 1000000 in
theorem alpha_precise : 2.29243166956 ≤ arcosh 5 ∧ arcosh 5 ≤ 2.29243166957 := by
  rw [← exp_le_exp,← exp_le_exp (x := arcosh 5)]
  constructor
  · apply le_trans _ exp_alpha.1
    rw [eighth]
    apply le_trans (pow_le_pow_left₀ (exp_pos _).le
      (Goldberg.Cert.exp_upper_real _ (by norm_num) (by norm_num)) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply le_trans exp_alpha.2
    rw [eighth]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2.29243166957:ℝ)/8) 13
    refine le_trans ?_ (pow_le_pow_left₀ ?_ h 8) <;>
      norm_num [Finset.sum_range_succ,Nat.factorial]

def v (j : ℕ) := 2*(j:ℝ)*arcosh 5/5

private theorem fifth (j : ℕ) : exp (v j)^5 = exp (arcosh 5)^(2*j) := by
  rw [← exp_nat_mul,← exp_nat_mul]
  unfold v
  push_cast
  ring_nf

theorem exp_v_a : 2.50170542130 ≤ exp (v 1) ∧ exp (v 1) ≤ 2.50170542131 := by
  have h := exp_alpha
  constructor
  · by_contra! ht
    have he := pow_lt_pow_left₀ ht (exp_pos _).le (by decide : 5 ≠ 0)
    rw [fifth] at he
    have h₁ := pow_le_pow_left₀ (by norm_num) h.1 (2*1)
    exact (not_le.mpr he) (le_trans (by norm_num) h₁)
  · by_contra! ht
    have he := pow_lt_pow_left₀ ht (by norm_num) (by decide : 5 ≠ 0)
    rw [fifth] at he
    have h₁ := pow_le_pow_left₀ (exp_pos _).le h.2 (2*1)
    exact (not_le.mpr he) (le_trans h₁ (by norm_num))

theorem exp_v_b : 6.25853001498 ≤ exp (v 2) ∧ exp (v 2) ≤ 6.25853001499 := by
  have h := exp_alpha
  constructor
  · by_contra! ht
    have he := pow_lt_pow_left₀ ht (exp_pos _).le (by decide : 5 ≠ 0)
    rw [fifth] at he
    have h₁ := pow_le_pow_left₀ (by norm_num) h.1 (2*2)
    exact (not_le.mpr he) (le_trans (by norm_num) h₁)
  · by_contra! ht
    have he := pow_lt_pow_left₀ ht (by norm_num) (by decide : 5 ≠ 0)
    rw [fifth] at he
    have h₁ := pow_le_pow_left₀ (exp_pos _).le h.2 (2*2)
    exact (not_le.mpr he) (le_trans h₁ (by norm_num))

end Goldberg.Node
