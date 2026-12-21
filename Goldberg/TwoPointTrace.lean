import Goldberg.WordsFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Goldberg.TwoPoint

open Goldberg.Words

/-- The inverse formula on determinant-one integral matrices. -/
def adjugate (V : ZMatrix) : ZMatrix := ⟨V.d,-V.b,-V.c,V.a⟩

def conjugate (V X : ZMatrix) : ZMatrix := (V.mul X).mul (adjugate V)

/-- Trace of the peripheral product for the two-position (2,1) case. -/
theorem relative_trace (V : ZMatrix) (hdet : V.a*V.d - V.b*V.c = 1) :
    ((powA 2).mul (conjugate V (powB 1))).trace = 2 - 8 * V.d^2 := by
  simp [ZMatrix.trace,ZMatrix.mul,conjugate,adjugate,powA,powB]
  nlinarith only [hdet]

theorem lower_right_sq_eq_one (V : ZMatrix)
    (hdet : V.a*V.d - V.b*V.c = 1) (hd : V.d ≠ 0)
    (ht : |((powA 2).mul (conjugate V (powB 1))).trace| ≤ 14) :
    V.d^2 = 1 := by
  rw [relative_trace V hdet] at ht
  have hsq : V.d^2 ≤ 2 := by linarith [(abs_le.mp ht).1]
  have hlo : -1 ≤ V.d := by
    by_contra! hn
    have he : V.d ≤ -2 := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show V.d+2 ≤ 0 by omega) (show V.d-2 ≤ 0 by omega)]
  have hhi : V.d ≤ 1 := by
    by_contra! hn
    have he : 2 ≤ V.d := by omega
    nlinarith [mul_nonneg (show 0 ≤ V.d-2 by omega) (show 0 ≤ V.d+2 by omega)]
  rcases (show V.d = -1 ∨ V.d = 1 by omega) with h | h <;> rw [h] <;> decide

/-- A single parabolic conjugator carries both standard peripheral generators to the
given pair. This makes the common conjugacy explicit, including the sign of V. -/
theorem simultaneous_conjugator (V : ZMatrix)
    (hdet : V.a*V.d - V.b*V.c = 1) (hd : V.d ≠ 0) (hb : 2 ∣ V.b)
    (ht : |((powA 2).mul (conjugate V (powB 1))).trace| ≤ 14) :
    ∃ k : ℤ, conjugate (powA k) (powA 2) = powA 2 ∧
      conjugate (powA k) (powB 1) = conjugate V (powB 1) := by
  have hsq := lower_right_sq_eq_one V hdet hd ht
  obtain ⟨j,hj⟩ := hb
  refine ⟨j*V.d, ?_, ?_⟩
  · unfold conjugate adjugate ZMatrix.mul powA
    congr 1 <;> ring
  · rw [hj] at hdet
    unfold conjugate adjugate ZMatrix.mul powA powB
    congr 1 <;> simp only [hj] <;>
      nlinarith [hsq, congrArg (fun x : ℤ => 8*j^2*x) hsq,
        congrArg (fun x : ℤ => 4*j*x) hsq]

/-- Eliminate determinant and parity assumptions for the actual relative word. -/
theorem simultaneous_conjugator_runs (u : Runs)
    (ht : |((powA 2).mul (conjugate (runMatrix u) (powB 1))).trace| ≤ 14) :
    ∃ k : ℤ, conjugate (powA k) (powA 2) = powA 2 ∧
      conjugate (powA k) (powB 1) = conjugate (runMatrix u) (powB 1) := by
  obtain ⟨_,B,_,_,_,hb,_,hd⟩ := runMatrix_congruences u
  exact simultaneous_conjugator _ (runMatrix_det_one u) (by omega) ⟨B,hb⟩ ht

end Goldberg.TwoPoint
