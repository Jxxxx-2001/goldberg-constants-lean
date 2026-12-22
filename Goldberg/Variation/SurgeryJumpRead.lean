import Goldberg.Variation.SurgeryL1

/-! Read out the negative modes through any uniformly bounded vector family.
The conjugation occurs on the coefficients before extension. -/
noncomputable section
namespace Goldberg.Surgery
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]

private def negFamily (f : ℕ → E) : ℤ → E
  | .ofNat _ => 0
  | .negSucc n => f n

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
private theorem negFamily_bound {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∀ i, ‖negFamily f i‖ ≤ 1 := by
  rintro (i|n)
  · simp [negFamily]
  exact hf n

def conjugateLift (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1) : Seq1 →L[ℝ] E :=
  ((lift₁ (negFamily f) 1 zero_le_one (negFamily_bound hf)).restrictScalars ℝ).comp
    conj1.toContinuousLinearEquiv.toContinuousLinearMap

theorem conjugateLift_norm (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖conjugateLift f hf‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let L := lift₁ (negFamily f) 1 zero_le_one (negFamily_bound hf)
  change ‖L (conj1 x)‖ ≤ 1 * ‖x‖
  have ht : ‖L‖ ≤ 1 := norm_lift₁_le ..
  exact (L.le_opNorm _).trans (by rw [conj1.norm_map]; gcongr)

theorem conjugateLift_eval (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1)
    (e : E →L[ℂ] ℂ) (x : Seq1) :
    e (conjugateLift f hf x) = ∑' n, conj (neg1 n x) * e (f n) := by
  have hs : Summable (fun n => conj (neg1 n x) • f n) := by
    apply Summable.of_norm_bounded (neg1_sum x)
    intro n
    rw [norm_smul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf n)
  have h : conjugateLift f hf x = ∑' n, conj (neg1 n x) • f n := by
    change lift₁ (negFamily f) 1 zero_le_one (negFamily_bound hf) (conj1 x) = _
    rw [lift₁_neg _ _ _ _ (fun _ => rfl)]
    rfl
  rw [h,e.map_tsum hs]
  simp only [map_smul,smul_eq_mul]

end Goldberg.Surgery
