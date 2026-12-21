import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Simultaneous first-order separation. Inactive coordinates are completely free. -/
noncomputable section
namespace Goldberg
open Set
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Gordan's alternative with an arbitrary active set.
The weights are independent of the test direction. -/
theorem simultaneous_weights (A : Set ι) (V : ι → E →ₗ[ℝ] ℝ)
    (noDecrease : ¬ ∃ d : E, ∀ i ∈ A, V i d < 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, 0 < w i → i ∈ A) ∧ ∀ d : E, ∑ i, w i * V i d = 0 := by
  let T : E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi V
  let O : Set (ι → ℝ) := A.pi (fun _ => Iio (0 : ℝ))
  have ho : IsOpen O := by
    have e : O = ⋂ i : A, {x : ι → ℝ | x i.val < 0} := by
      ext x
      simp only [O, mem_pi, mem_Iio, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h i => h _ i.property, fun h i hi => h ⟨i,hi⟩⟩
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i.val) continuous_const
  have hc : Convex ℝ O := convex_pi fun _ _ => convex_Iio _
  have dis : Disjoint O (LinearMap.range T : Set (ι → ℝ)) := by
    refine disjoint_left.mpr ?_
    rintro _ hx ⟨d,rfl⟩
    exact noDecrease ⟨d,hx⟩
  obtain ⟨L,b,hneg,hr⟩ := geometric_hahn_banach_open hc ho (LinearMap.range T).convex dis
  have hb : b ≤ 0 := by
    simpa only [map_zero] using hr 0 (LinearMap.range T).zero_mem
  have annihilate (d : E) : L (T d) = 0 := by
    by_contra h
    let t := (b-1)/L (T d)
    have k := hr (T (t • d)) ⟨t • d,rfl⟩
    rw [map_smul, map_smul, smul_eq_mul] at k
    dsimp [t] at k
    rw [div_mul_cancel₀ _ h] at k
    linarith
  have hone : 0 < L 1 := by
    have hk : (-1 : ι → ℝ) ∈ O := by
      intro i _
      change -(1 : ℝ) < 0
      exact neg_lt_zero.mpr one_pos
    have hn := hneg _ hk
    rw [map_neg] at hn
    linarith
  have positive (v : ι → ℝ) (hv : ∀ i ∈ A, 0 ≤ v i) : 0 ≤ L v := by
    by_contra! hn
    let t := L 1 / (-L v)
    have ht : 0 < t := div_pos hone (neg_pos.mpr hn)
    have hmem : (-1 : ι → ℝ) - t • v ∈ O := by
      intro i hi
      change -(1 : ℝ) - t * v i < 0
      linarith [mul_nonneg ht.le (hv i hi)]
    have hk := hneg _ hmem
    rw [map_sub, map_neg, map_smul, smul_eq_mul] at hk
    have he : t * (-L v) = L 1 := div_mul_cancel₀ _ (neg_pos.mpr hn).ne'
    linarith
  let e (i : ι) := (Pi.single i 1 : ι → ℝ)
  have hcoord (i : ι) : 0 ≤ L (e i) := by
    apply positive
    intro j _
    by_cases h : j = i
    · subst j; simp [e]
    · simp [e,h]
  have hexp (x : ι → ℝ) : (∑ i, L (e i) * x i) = L x := by
    have hx : (∑ i, x i • e i) = x := by
      ext j
      simp [Finset.sum_apply, e, Pi.single_apply]
    calc
      _ = ∑ i, L (x i • e i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_smul, smul_eq_mul, mul_comm]
      _ = L x := by rw [← map_sum, hx]
  refine ⟨fun i => L (e i)/L 1, fun i => div_nonneg (hcoord i) hone.le, ?_, ?_, ?_⟩
  · have h := hexp 1
    simp only [Pi.one_apply,mul_one] at h
    simp only [div_eq_mul_inv, ← Finset.sum_mul, h, mul_inv_cancel₀ hone.ne']
  · intro i hp
    by_contra hi
    have hn : 0 ≤ L (-e i) := by
      apply positive
      intro j hj
      have h : j ≠ i := fun h => hi (h ▸ hj)
      simp [e,h]
    rw [map_neg] at hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hn) hone.le)) hp
  · intro d
    calc
      _ = (∑ i, L (e i) * (T d) i) / L 1 := by
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        change L (e i) / L 1 * V i d = L (e i) * V i d * (L 1)⁻¹
        rw [div_eq_mul_inv,mul_right_comm]
      _ = 0 := by rw [hexp,annihilate,zero_div]

theorem weights_three (A B C : Prop) (x y z : E →ₗ[ℝ] ℝ)
    (h : ¬ ∃ d : E, (A → x d < 0) ∧ (B → y d < 0) ∧ (C → z d < 0)) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧
    (0 < u → A) ∧ (0 < v → B) ∧ (0 < w → C) ∧
    ∀ d : E, u * x d + v * y d + w * z d = 0 := by
  let active : Set (Fin 3) := {i | ![A,B,C] i}
  let V : Fin 3 → E →ₗ[ℝ] ℝ := ![x,y,z]
  have hn : ¬ ∃ d : E, ∀ i ∈ active, V i d < 0 := by
    rintro ⟨d,hd⟩
    exact h ⟨d,hd 0,hd 1,hd 2⟩
  obtain ⟨w,hw,hs,ha,hv⟩ := simultaneous_weights active V hn
  refine ⟨w 0,w 1,w 2,hw 0,hw 1,hw 2,?_,ha 0,ha 1,ha 2,?_⟩
  · simpa [Fin.sum_univ_succ,add_assoc] using hs
  · intro d
    simpa [Fin.sum_univ_succ,V,add_assoc] using hv d
end Goldberg
