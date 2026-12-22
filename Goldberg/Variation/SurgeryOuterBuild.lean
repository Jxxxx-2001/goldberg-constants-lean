import Goldberg.Variation.SurgeryOuterSeries

/-! Construct the real-linear outside evaluation including the inner rim.
There is no operator-norm summability hypothesis on the individual modes. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] ℂ} {c u : ℂ} {ρ : ℝ}

theorem exists_negative_eval
    (ha : ∀ x, Summable (fun n => ‖A n x‖)) (hb : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖)
    (hu : ‖u‖ ≤ 1) :
    ∃ L : E →L[ℝ] ℂ, ∀ x, L x = negativeSeries (fun n => A n x) u := by
  let l : E →ₗ[ℝ] ℂ :=
    { toFun := fun x => negativeSeries (fun n => A n x) u
      map_add' := by
        intro x y
        simp only [negativeSeries,map_add,add_mul]
        exact ((negativeSeries_bound (ha x) hu).1.tsum_add
          (negativeSeries_bound (ha y) hu).1)
      map_smul' := by
        intro r x
        simp only [negativeSeries,map_smul,Complex.real_smul,RingHom.id_apply,mul_assoc,
          tsum_mul_left] }
  have hl (x : E) : ‖l x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (negativeSeries_bound (ha x) hu).2.trans (hb x)
  exact ⟨l.mkContinuous 1 hl,fun _ => rfl⟩

theorem exists_outside (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (ha : ∀ x, Summable (fun n => ‖A n x‖)) (hb : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖) :
    ∃ O : ℂ → E →L[ℝ] ℂ, ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ →
      ∀ x, O w x = outerSeries c ρ (fun n => A n x) w := by
  have each (w : ℂ) : ∃ L : E →L[ℝ] ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ →
      ∀ x, L x = outerSeries c ρ (fun n => A n x) w := by
    by_cases h : ‖w‖ ≤ 1 ∧ ρ ≤ ‖w-c‖
    · have hl : ‖(ρ:ℂ)/(w-c)‖ ≤ 1 := by
        rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
        exact (div_le_one (hp.trans_le h.2)).mpr h.2
      have hr' : ‖conj (reflectedRatio c ρ w)‖ ≤ 1 := by
        rw [norm_conj]
        exact (ratio_inside hp hr h.1).le
      obtain ⟨L,hL⟩ := exists_negative_eval ha hb hl
      obtain ⟨R,hR⟩ := exists_negative_eval ha hb hr'
      refine ⟨-L + w^2 • (conjCLE.toContinuousLinearMap.comp R),?_⟩
      intro _ _ x
      change -L x + w^2 * conj (R x) = _
      rw [hL,hR]
      rfl
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose O hO using each
  exact ⟨O,hO⟩

end Goldberg.Surgery
