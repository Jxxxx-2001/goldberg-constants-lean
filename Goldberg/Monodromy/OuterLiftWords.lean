import Goldberg.Monodromy.WordsFree
import Goldberg.Shared.FirstAnnulusMatrix
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Bridge from integral alternating words to actual matrices in Γ(2). -/
namespace Goldberg.Outer
open Words BelgianChocolate.FirstAnnulus
open scoped MatrixGroups

def gen (b : Bool) : SL(2,ℤ) := if b then zeroGenerator else oneGenerator

def wordSL : Runs → SL(2,ℤ)
  | [] => 1
  | r :: t => gen r.isA ^ r.power * wordSL t

def entries (g : SL(2,ℤ)) : ZMatrix := ⟨g 0 0,g 0 1,g 1 0,g 1 1⟩

theorem entries_mul (g h : SL(2,ℤ)) : entries (g*h) = (entries g).mul (entries h) := by
  simp [entries,ZMatrix.mul,Matrix.mul_apply,Fin.sum_univ_two]

theorem entries_eq {g h : SL(2,ℤ)} (he : entries g = entries h) : g = h := by
  simp only [entries,ZMatrix.mk.injEq] at he
  ext i j
  fin_cases i <;> fin_cases j
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

theorem entries_gen_zpow (b : Bool) (n : ℤ) :
    entries (gen b ^ n) = evalRun ⟨b,n⟩ := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; cases b <;> decide
  | succ n ih =>
    rw [zpow_add, zpow_one, entries_mul,ih]
    cases b <;>
      simp [evalRun,ZMatrix.mul,powA,powB,entries,gen,zeroGenerator,oneGenerator] <;> ring
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,entries_mul,ih]
    rw [show entries ((gen b)⁻¹) = evalRun ⟨b,-1⟩ by cases b <;> decide]
    cases b <;> simp [evalRun, ZMatrix.mul,powA,powB] <;> ring

theorem entries_wordSL (w : Runs) : entries (wordSL w) = runMatrix w := by
  induction w with
  | nil => decide
  | cons r t ih =>
    rw [wordSL, entries_mul, entries_gen_zpow, ih]
    rfl

theorem wordSL_trace (w : Runs) :
    Matrix.trace (↑(wordSL w) : Matrix (Fin 2) (Fin 2) ℤ) = (runMatrix w).trace := by
  rw [← entries_wordSL,Matrix.trace_fin_two]
  rfl

theorem gen_mem (b : Bool) : gen b ∈ CongruenceSubgroup.Gamma 2 := by
  cases b
  · exact oneGenerator_mem_gammaTwo
  · exact zeroGenerator_mem_gammaTwo

theorem wordSL_mem (w : Runs) : wordSL w ∈ CongruenceSubgroup.Gamma 2 := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons r t ih => exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (gen_mem _) _) ih

/-- Balanced division by twice the pivot. Opposite parity excludes ties. -/
theorem reduce_even (x y : ℤ) (hy : y ≠ 0) (hd : x % 2 ≠ y % 2) :
    ∃ n : ℤ, (x - 2*n*y).natAbs < y.natAbs := by
  let k := (x+|y|)/(2*y)
  let r := (x+|y|)%(2*y)
  have hn : 2*y ≠ 0 := mul_ne_zero (by decide) hy
  have hl : 0 ≤ r := Int.emod_nonneg _ hn
  have hu : r < 2*|y| := by
    have h := Int.emod_lt (x+|y|) hn
    rwa [Int.natCast_natAbs, abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at h
  have he : r + 2 * k * y = x + |y| := by
    rw [mul_right_comm]
    exact Int.emod_add_mul_ediv _ _
  have hr : r ≠ 0 := by
    intro e
    rw [e,zero_add,mul_assoc] at he
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at he
      omega
    rw [abs_of_nonpos h] at he
    omega
  refine ⟨k,?_⟩
  have h : x-2*k*y = r-|y| := by linarith
  rw [h]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at *
    omega
  rw [abs_of_nonpos hy] at *
  omega

end Goldberg.Outer
