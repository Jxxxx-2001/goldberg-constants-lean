import Goldberg.DerivativeBounds.NodeStatement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute Fourier summability and estimates for geometric subsequences. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped ComplexConjugate

variable {c : ℤ → ℝ} {w M : ℝ}

theorem summable_coeff (hw : 0 < w) (hw' : w < 1)
    (hc : ∀ k : ℤ, |c k| ≤ M*w^k.natAbs) : Summable c := by
  apply Summable.of_norm_bounded (f := c)
    (g := fun k : ℤ => M*w^k.natAbs) _ (by simpa [Real.norm_eq_abs] using hc)
  have hs := (summable_geometric_of_lt_one hw.le hw').mul_left M
  exact summable_int_iff_summable_nat_and_neg.mpr (by simpa using And.intro hs hs)

theorem summable_sample (hs : Summable (fun n => |c n|)) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun k : ℤ => (c k : ℂ) * z^k) := by
  apply Summable.of_norm_bounded hs
  intro i
  simp [norm_zpow,hz]

theorem conj_unit {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn,mul_conj',hz]
  simp

theorem sample_conj (c : ℤ → ℝ) (z : ℂ) :
    sample c (conj z) = conj (sample c z) := by
  unfold sample
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro i
  rw [map_mul,map_zpow₀,Complex.conj_ofReal]

theorem tsum_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    ∑' k, f k = f 0 + (∑' j : ℕ, f ((j:ℤ)+1)) + ∑' j : ℕ, f (-((j:ℤ)+1)) := by
  have hp : Summable (fun k : ℕ => f k) := hf.comp_injective Nat.cast_injective
  have hn : Summable (fun k : ℕ => f (-((k:ℤ)+1))) := hf.comp_injective @Int.negSucc.inj
  rw [tsum_of_nat_of_neg_add_one hp hn,hp.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one]

theorem geom_tail {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    (hw : 0 < w) (hw' : w < 1) (M : ℝ) (a b : ℕ) (ha : 0 < a)
    (hf : ∀ j : ℕ, ‖f j‖ ≤ M*w^(a*j+b)) :
    ‖∑' j, f j‖ ≤ M*w^b / (1-w^a) := by
  have hw₀ : 0 ≤ w^a := by positivity
  have hw₁ : w^a < 1 := pow_lt_one₀ hw.le hw' ha.ne'
  have h := (hasSum_geometric_of_lt_one hw₀ hw₁).mul_left (M*w^b)
  have hg (j : ℕ) : ‖f j‖ ≤ M*w^b * (w^a)^j := by
    rw [← pow_mul,mul_assoc,← pow_add,add_comm]
    exact hf j
  exact (tsum_of_norm_bounded h hg).trans_eq (by rw [div_eq_mul_inv])

end Goldberg.Node
