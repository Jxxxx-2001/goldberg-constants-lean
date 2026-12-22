import Goldberg.DerivativeBounds.Core
import Goldberg.DerivativeBounds.ModeSumReal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Relate the exact list folds of the rational certificate to the corresponding
finite sums over the reals. No numerical row is expanded here. -/
noncomputable section
namespace Goldberg.Cert
open Annular

theorem range_fold_cast (N : ℕ) (x : ℚ) (f : ℕ → ℚ) :
    (((List.range N).foldl (fun a i => a + f i) x : ℚ) : ℝ) =
    (∑ i ∈ Finset.range N, (f i : ℝ)) + (x : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Rat.cast_add,ih,Finset.sum_range_succ,add_right_comm]

def coeffAt (x y : ℚ) (i : ℕ) : ℚ := ((coeff x y 6)[i]?).getD 0

theorem zipped (x y : ℚ) {D : ℕ} (hD : D ≤ 6) :
    (coeff x y D).zipIdx = (List.range (D+1)).map (fun i => (coeffAt x y i,i)) := by
  have hlen : (coeff x y D).length = D + 1 := by
    simp only [coeff,List.length_take,List.length_cons,List.length_nil]
    omega
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  rw [List.getElem_zipIdx hi,List.getElem_map,List.getElem_range,Nat.zero_add]
  have hi' : i < (coeff x y 6).length := by
    rw [List.length_zipIdx,hlen] at hi
    simp only [coeff,List.length_take,List.length_cons,List.length_nil]
    omega
  simp only [coeffAt,List.getElem?_eq_getElem hi',Option.getD_some]
  simp only [coeff,List.getElem_take]

set_option maxHeartbeats 600000 in
theorem coeffAt_cast (x y : ℚ) {i : ℕ} (hi : i ≤ 6) :
    (coeffAt x y i : ℝ) = geometricExpCoeff x y i := by
  interval_cases i <;>
    norm_num [coeffAt,coeff,geometricExpCoeff,Finset.sum_range_succ,
      Nat.choose,Nat.factorial] <;> ring

theorem weight_cast (q : ℚ) (pos : Bool) (n i j : ℕ) :
    let k := if pos then (n+i)-j else i-(n+j)
    ((if k == 0 then 1 else 1-(k : ℚ)*q^(k-1) : ℚ) : ℝ) =
      1 - projectionWeight q (signedIndex pos n + (i:ℤ) - j) := by
  intro k
  let m := signedIndex pos n + (i:ℤ) - j
  have hkm : k = m.toNat := by
    cases pos <;> simp [k,m,signedIndex] <;> omega
  change _ = 1 - projectionWeight q m
  by_cases hm : 0 < m
  · have h : k ≠ 0 := by omega
    simp [projectionWeight,hm,h,hkm.symm]
  · have h : k = 0 := by omega
    simp [h,projectionWeight,hm]

theorem loss_cast (x y t : ℚ) (n D : ℕ) (pos : Bool) (hD : D ≤ 6) :
    (loss x y t n D pos : ℝ) = modeLoss r R x y t n D pos := by
  dsimp only [loss,modeLoss]
  rw [zipped _ _ hD,zipped _ _ hD]
  simp only [List.foldl_map,range_fold_cast,Rat.cast_mul,Rat.cast_zero,add_zero]
  erw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeffAt_cast _ _ (by have := Finset.mem_range.mp hi; omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeffAt_cast _ _ (by have := Finset.mem_range.mp hj; omega), weight_cast (R/t) pos n i j]
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,mul_assoc]

private theorem amplitude_cast (C a b : ℚ) (n : ℕ) :
    ((if n == 1 then a else if n == 2 then b else C / ((n : ℚ)*U^n) : ℚ) : ℝ) =
      amplitude C U a b n := by
  by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;> simp [amplitude,h1,h2]

theorem side_cast (t C P S E scale : ℚ) (N D : ℕ) (pos : Bool) (a b : ℚ) (hD : D ≤ 6) :
    (side t C P S E scale N D pos a b : ℝ) =
      sideBound r R U t C P S E scale N D pos a b := by
  dsimp only [side,sideBound]
  rw [range_fold_cast]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
      amplitude_cast,loss_cast P S t _ D pos hD]
  · simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_one]

end Goldberg.Cert
