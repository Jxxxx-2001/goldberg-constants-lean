import Goldberg.Variation.SurgeryL1
import Goldberg.Variation.SurgeryMonomial
import Goldberg.Variation.SurgeryOuterAssembly

/-! Negative-frequency projection and finitely supported traces. -/
noncomputable section
namespace Goldberg.Surgery
open Complex

theorem negative_projection {c : ℂ} {ρ r : ℝ}
    (e : ℂ → Seq1 →L[ℂ] ℂ)
    (he : ∀ w ∈ overlap c ρ r, ∀ i, e w (basis1 i) = mode c ρ r w i) :
    ∃ P : Seq1 →L[ℝ] Seq1, ∀ w ∈ overlap c ρ r, ∀ x,
      e w (P x) = negativeSeries (fun n => neg1 n x) (ρ/(w-c)) := by
  let v : ℤ → Seq1 := fun i => if i < 0 then basis1 i else 0
  have hv : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    unfold v
    split <;> simp
  have hp : ∀ n : ℕ, v n = 0 := fun n => ite_eq_right (by omega)
  refine ⟨(lift₁ v 1 zero_le_one hv).restrictScalars ℝ,fun w hw x => ?_⟩
  change e w (lift₁ v 1 zero_le_one hv x) = _
  have hn : Summable (fun n : ℕ => neg1 n x • v (-((n:ℤ)+1))) :=
    (summable_lift₁ v 1 hv x).comp_injective @Int.negSucc.inj
  rw [lift₁_neg v 1 zero_le_one hv hp,(e w).map_tsum hn]
  apply tsum_congr
  intro n
  have h : v (-((n:ℤ)+1)) = basis1 (-((n:ℤ)+1)) := ite_eq_left (by omega)
  rw [h,map_smul,he w hw,mode_neg_succ,smul_eq_mul]

theorem quadratic_trace (a b d : ℂ) : ∃ x : Seq1, (fun n => neg1 n x) = 0 ∧
    (fun n => pos1 n x) = quadraticMode a b d := by
  refine ⟨a • basis1 0 + b • basis1 1 + d • basis1 2,?_,?_⟩
  · funext n
    simp only [neg1_apply,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
      basis1_apply,Pi.zero_apply]
    simp only [ite_false, smul_zero, add_zero, show -((n:ℤ)+1) ≠ 0 by omega,show -((n:ℤ)+1) ≠ 1 by omega,
      show -((n:ℤ)+1) ≠ 2 by omega]
  · funext n
    simp only [pos1_apply,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
      basis1_apply,quadraticMode]
    by_cases h0 : n = 0
    · subst n; norm_num
    by_cases h1 : n = 1
    · subst n; norm_num
    by_cases h2 : n = 2
    · subst n; norm_num
    simp [h0,h1,h2, show (n:ℤ) ≠ 1 by omega,
      show (n:ℤ) ≠ 2 by omega]

theorem pole_trace (ρ : ℝ) (a : ℂ) : ∃ x : Seq1,
    (fun n => neg1 n x) = poleMode a ρ ∧ (fun n => pos1 n x) = 0 := by
  refine ⟨(a / (ρ:ℂ)) • basis1 (-1),?_,?_⟩
  · funext n
    simp only [neg1_apply,lp.coeFn_smul,Pi.smul_apply,basis1_apply,poleMode]
    simp only [show (-((n:ℤ) + 1) = -1) = (n = 0) by apply propext; omega]
    split <;> simp
  · funext n
    simp [pos1_apply,lp.coeFn_smul,basis1_apply,show (n:ℤ) ≠ -1 by omega]

end Goldberg.Surgery
