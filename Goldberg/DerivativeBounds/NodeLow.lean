import Goldberg.DerivativeBounds.NodeEnvelope
import Goldberg.DerivativeBounds.NodeTable
import Goldberg.DerivativeBounds.NodeTwo
import Goldberg.DerivativeBounds.NodeTheta

/-! The four signed low modes, with the sampling and aliasing errors included. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

variable {c : ℤ → ℝ} {σ m x y z t : ℝ} {a b : ℂ}

theorem Table.low (T : Table m a b x y z t)
    (hl : 0.11617 ≤ σ) (hu : σ ≤ 0.11618) (ht : majorized c σ 66)
    (hm : c 0 = m) (ha : Close (sample c ζ₅) a) (hb : Close (sample c (ζ₅^2)) b) :
    Low c σ x y z t := by
  have hp : 0 < σ/0.7 := by
    have : 0 < σ := by linarith
    positivity
  have hq : σ/0.7 ≤ 0.166 := by rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith
  have step {n : ℤ} {u v : ℂ} {r R s : ℝ} (h : n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2)
      (hw : Weights n u v) (hr : 0 < r) (hr' : r ≤ R)
      (hs : |approx m a b u v| + 0.000064 +
        (if n.natAbs = 1 then 0.069 else 0.319) ≤ s*r) : |c n| ≤ s*R := by
    have h1 := recover_error ha hb T.left T.right hw
    rw [hm] at h1
    have hn : n ≠ 0 := by omega
    have hn' : n.natAbs ≤ 2 := by omega
    have h2 := (recover_le hp (by linarith) ht ζ₅_norm ζ₅_pow ζ₅_ne hn hn').trans
      (alias_small hp hq h)
    have h3 : |c n| ≤ s*r := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [le_abs_self (approx m a b u v),neg_le_abs (approx m a b u v)]
    exact h3.trans (mul_le_mul_of_nonneg_left hr' (nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans h3) hr))
  have hsq : 2*(0.11617:ℝ)^2 ≤ 2*σ^2 := by gcongr
  exact ⟨step (by decide) weights_pos1 (by norm_num) hl T.pos1,
    step (by decide) weights_pos2 (by norm_num) hsq T.pos2,
    step (by decide) weights_neg1 (by norm_num) hl T.neg1,
    step (by decide) weights_neg2 (by norm_num) hsq T.neg2⟩

theorem low_two (hl : 0.06084 ≤ σ) (hu : σ ≤ 0.06085) (ht : majorized c σ 59)
    (hm : c 0 = 2) (hs : ∀ k : ℕ, c (-(k:ℤ)) = (-1:ℝ)^k * c k)
    (hv : sample c I = (1-I)*y₀) : Low c σ 15 19 15 19 := by
  have hp : 0 < σ/0.7 := by
    have : 0 < σ := by linarith
    positivity
  have hq : σ/0.7 ≤ 0.087 := by rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.7)]; linarith
  have err (n : ℕ) : 59*(σ/0.7)^n/(1-(σ/0.7)^2) ≤ 59*0.087^n/(1-0.087^2) := by
    have hd : (0:ℝ) < 1-0.087^2 := by norm_num
    gcongr
  obtain ⟨h1,h2⟩ := two_le hp (by linarith) ht hs
  obtain ⟨hy,hy'⟩ := y₀_bounds
  rw [hv] at h1 h2
  rw [hm] at h2
  norm_num [mul_re,mul_im,abs_neg,abs_of_pos (show 0 < y₀ by linarith),
    abs_of_neg (show y₀ - 2 < 0 by linarith)] at h1 h2
  have e3 := err 3
  have e4 := err 4
  norm_num at e3 e4
  have h3 : |c 1| ≤ 15*σ := by linarith
  have h4 : |c 2| ≤ 19*(2*σ^2) := by nlinarith
  have hn := hs 1
  have hn' := hs 2
  norm_num at hn hn'
  exact ⟨h3,h4,by rwa [hn,abs_neg],by rwa [hn']⟩

end Goldberg.Node
