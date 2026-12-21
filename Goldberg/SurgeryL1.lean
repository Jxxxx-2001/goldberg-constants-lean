import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.Star

/-! Normalized Laurent coefficients. A uniformly bounded family in any
complex Banach space extends uniquely to the ℓ¹ space of the integer lattice. -/
noncomputable section
namespace Goldberg.Surgery
open scoped ComplexConjugate

abbrev Seq1 := lp (fun _ : ℤ => ℂ) 1

def basis1 (i : ℤ) : Seq1 := lp.single 1 i 1

theorem basis1_apply (i j : ℤ) : basis1 i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [basis1]
  · rw [basis1,lp.single_apply_ne _ _ _ h,ite_eq_right h]

@[simp] theorem norm_basis1 (i : ℤ) : ‖basis1 i‖ = 1 := by
  rw [basis1,lp.norm_single zero_lt_one,norm_one]

theorem hasSum_basis1 (x : Seq1) : HasSum (fun i => x i • basis1 i) x := by
  refine (lp.hasSum_single (by simp) x).congr_fun ?_
  intro i
  rw [basis1,← lp.single_smul,smul_eq_mul,mul_one]

theorem hasSum_norm1 (x : Seq1) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (by simp) x

theorem summable_norm (x : Seq1) : Summable (fun i => ‖x i‖) :=
  (hasSum_norm1 x).summable

section Lift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable (v : ℤ → F) (C : ℝ) (hc : 0 ≤ C) (hv : ∀ i, ‖v i‖ ≤ C)

omit [CompleteSpace F] in
include hv in
private theorem term_le (x : Seq1) (i : ℤ) : ‖x i • v i‖ ≤ C * ‖x i‖ := by
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)

include hv in
theorem summable_lift₁ (x : Seq1) : Summable (fun i => x i • v i) :=
  Summable.of_norm_bounded ((summable_norm x).mul_left C) (term_le v C hv x)

def lift₁ (v : ℤ → F) (C : ℝ) (_hc : 0 ≤ C) (hv : ∀ i, ‖v i‖ ≤ C) : Seq1 →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun x := ∑' i, x i • v i
      map_add' x y := by
        simp only [lp.coeFn_add,Pi.add_apply,add_smul]
        exact (summable_lift₁ v C hv x).tsum_add (summable_lift₁ v C hv y)
      map_smul' a x := by
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
        exact Summable.tsum_const_smul a (summable_lift₁ v C hv x) }
    C (fun x => tsum_of_norm_bounded ((hasSum_norm1 x).mul_left C) (term_le v C hv x))

theorem lift₁_apply (x : Seq1) :
    lift₁ v C hc hv x = ∑' i, x i • v i := rfl

@[simp] theorem lift₁_basis (i : ℤ) : lift₁ v C hc hv (basis1 i) = v i := by
  rw [lift₁_apply,tsum_eq_single i]
  · simp [basis1_apply]
  · intro j hj
    simp [basis1_apply,hj]

theorem norm_lift₁_le : ‖lift₁ v C hc hv‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  rw [lift₁_apply]
  exact tsum_of_norm_bounded ((hasSum_norm1 x).mul_left C) (term_le v C hv x)

end Lift

def coord1 (i : ℤ) : Seq1 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun x := x i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm one_ne_zero x i)

@[simp] theorem coord1_apply (i : ℤ) (x : Seq1) : coord1 i x = x i := rfl

theorem norm_coord1_le (i : ℤ) : ‖coord1 i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [coord1_apply,one_mul]
  exact lp.norm_apply_le_norm one_ne_zero x i

def conj1 : Seq1 ≃ₗᵢ[ℝ] Seq1 where
  toLinearEquiv := (starL' ℝ : Seq1 ≃L[ℝ] Seq1).toLinearEquiv
  norm_map' x := norm_star x

@[simp] theorem conj1_apply (x : Seq1) (i : ℤ) : conj1 x i = conj (x i) := rfl

def neg1 (n : ℕ) : Seq1 →L[ℝ] ℂ := (coord1 (-((n:ℤ)+1))).restrictScalars ℝ
def pos1 (n : ℕ) : Seq1 →L[ℝ] ℂ := (coord1 n).restrictScalars ℝ

@[simp] theorem neg1_apply (n : ℕ) (x : Seq1) : neg1 n x = x (-((n:ℤ)+1)) := rfl
@[simp] theorem pos1_apply (n : ℕ) (x : Seq1) : pos1 n x = x n := rfl

theorem neg1_sum (x : Seq1) : Summable (fun n => ‖neg1 n x‖) :=
  (summable_norm x).comp_injective @Int.negSucc.inj

theorem pos1_sum (x : Seq1) : Summable (fun n => ‖pos1 n x‖) :=
  (summable_norm x).comp_injective Nat.cast_injective

theorem neg1_pos1_eq (x : Seq1) :
    (∑' n, ‖neg1 n x‖) + (∑' n, ‖pos1 n x‖) = ‖x‖ := by
  rw [add_comm]
  exact (tsum_of_nat_of_neg_add_one (f := fun i : ℤ => ‖x i‖)
    (pos1_sum x) (neg1_sum x)).symm.trans (hasSum_norm1 x).tsum_eq

theorem neg1_bound (x : Seq1) : (∑' n, ‖neg1 n x‖) ≤ ‖x‖ :=
  (le_add_of_nonneg_right (tsum_nonneg fun n => norm_nonneg (pos1 n x))).trans_eq
    (neg1_pos1_eq x)

theorem pos1_bound (x : Seq1) : (∑' n, ‖pos1 n x‖) ≤ ‖x‖ :=
  (le_add_of_nonneg_left (tsum_nonneg fun n => norm_nonneg (neg1 n x))).trans_eq
    (neg1_pos1_eq x)

theorem lift₁_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (v : ℤ → F) (C : ℝ) (hc : 0 ≤ C) (hv : ∀ i, ‖v i‖ ≤ C)
    (h : ∀ n : ℕ, v n = 0) (x : Seq1) :
    lift₁ v C hc hv x = ∑' n : ℕ, neg1 n x • v (-((n:ℤ)+1)) := by
  have hs := summable_lift₁ v C hv x
  rw [lift₁_apply,tsum_of_nat_of_neg_add_one (f := fun i : ℤ => x i • v i)
    (hs.comp_injective Nat.cast_injective) (hs.comp_injective @Int.negSucc.inj)]
  have h0 : (∑' n : ℕ, x n • v n) = 0 := by simp [h]
  rw [h0,zero_add]
  rfl

end Goldberg.Surgery
