import Goldberg.DerivativeBounds.NodeRoot
import Goldberg.DerivativeBounds.NodeDFT
import Goldberg.Definitions.BandConstants

/-! Rigorous perturbation of the primitive fifth root and both samples. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped ComplexConjugate

def Close (z w : ℂ) : Prop := ‖z-w‖ ≤ 0.00001

theorem Close.star {z w : ℂ} (h : Close z w) : Close (conj z) (conj w) := by
  unfold Close
  rw [← map_sub, norm_conj]
  exact h

def Weights (n : ℤ) (u v : ℂ) : Prop :=
  Close (ζ₅^(-n)) u ∧ Close ((ζ₅^2)^(-n)) v

theorem weights_pos1 : Weights 1 (conj rootOne) (conj rootTwo) := by
  unfold Weights
  have h : ‖ζ₅^2‖ = 1 := by rw [norm_pow,ζ₅_norm,one_pow]
  rw [zpow_neg,zpow_one,zpow_neg,zpow_one,← conj_unit ζ₅_norm,← conj_unit h]
  exact ⟨Close.star ζ₅_one,Close.star ζ₅_two⟩

theorem weights_neg1 : Weights (-1) rootOne rootTwo := by
  unfold Weights
  rw [neg_neg,zpow_one,zpow_one]
  exact ⟨ζ₅_one,ζ₅_two⟩

private theorem fourth : (ζ₅^2)^2 = conj ζ₅ := by
  have hn : ζ₅ ≠ 0 := norm_ne_zero_iff.mp (by rw [ζ₅_norm]; exact one_ne_zero)
  rw [← pow_mul,conj_unit ζ₅_norm]
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn]
  exact ζ₅_pow

theorem weights_pos2 : Weights 2 (conj rootTwo) rootOne := by
  unfold Weights
  have h : ‖ζ₅^2‖ = 1 := by rw [norm_pow,ζ₅_norm,one_pow]
  rw [zpow_neg,zpow_ofNat,zpow_neg,zpow_ofNat,fourth,conj_unit ζ₅_norm,inv_inv,
    ← conj_unit h]
  exact ⟨Close.star ζ₅_two,ζ₅_one⟩

theorem weights_neg2 : Weights (-2) rootTwo (conj rootOne) := by
  unfold Weights
  rw [neg_neg,zpow_ofNat,zpow_ofNat,fourth]
  exact ⟨ζ₅_two,Close.star ζ₅_one⟩

def approx (m : ℝ) (a b u v : ℂ) : ℝ :=
  m + 2/5 * ((a*(u-1)).re + (b*(v-1)).re)

theorem mul_error {z w u v : ℂ} (hz : Close z w) (hu : Close u v)
    (hb : ‖w‖ ≤ 6) (ht : ‖u‖ = 1) :
    |(z*(u-1)).re - (w*(v-1)).re| ≤ 0.00008 := by
  rw [← sub_re]
  have h1 : ‖u-1‖ ≤ 2 := by nlinarith [norm_sub_le u (1:ℂ),norm_one (α := ℂ)]
  apply (abs_re_le_norm _).trans
  rw [show z*(u-1)-w*(v-1)=(z-w)*(u-1)+w*(u-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hz h1 (norm_nonneg _) (by norm_num))
    (mul_le_mul hb hu (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem recover_error {c : ℤ → ℝ} {a b u v : ℂ} {n : ℤ}
    (hf : Close (sample c ζ₅) a) (hg : Close (sample c (ζ₅^2)) b)
    (ha : ‖a‖ ≤ 6) (hb : ‖b‖ ≤ 6) (hw : Weights n u v) :
    |recover c ζ₅ n - approx (c 0) a b u v| ≤ 0.000064 := by
  have h1 := mul_error hf hw.1 ha (by rw [norm_zpow,ζ₅_norm,one_zpow])
  have h2 := mul_error hg hw.2 hb (by rw [norm_zpow,norm_pow,ζ₅_norm,one_pow,one_zpow])
  unfold recover approx
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem alias_small {w : ℝ} (hw : 0 < w) (hw' : w ≤ 0.166)
    {n : ℤ} (h : n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2) :
    error w n ≤ if n.natAbs = 1 then 0.069 else 0.319 := by
  have hp : 0 < 1 - w ^ 5 := by
    have := pow_le_pow_left₀ hw.le hw' 5
    linarith
  have hm (k : ℕ) : w^k ≤ 0.166^k := pow_le_pow_left₀ hw.le hw' _
  unfold error
  rcases h with rfl|rfl|rfl|rfl <;> norm_num <;>
    rw [div_le_iff₀ hp] <;> linarith [hm 3,hm 4,hm 5,hm 6,hm 7]

end Goldberg.Node
