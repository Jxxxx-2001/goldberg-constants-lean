import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! A holomorphic scalar function of positive integral weight below twelve,
with the S and T laws and zero limit at infinity, is identically zero. -/
noncomputable section
namespace Goldberg.Node
open UpperHalfPlane ModularForm SlashInvariantForm Filter
open scoped MatrixGroups Topology

theorem small_weight_zero {f : ℂ → ℂ} {k : ℕ} (hk : k < 12)
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hT : ∀ z : ℂ, 0 < z.im → f (z+1) = f z)
    (hS : ∀ z : ℂ, 0 < z.im → f (-1/z) = z^k * f z)
    (hinfty : Tendsto (fun w : ℍ => f w) atImInfty (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → f z = 0 := by
  let F := fun w : ℍ => f w
  have h₁ : (F ∣[(k:ℤ)] ModularGroup.S) = F := by
    funext w
    rw [SL_slash_apply,ModularGroup.denom_S,zpow_neg,zpow_natCast]
    have hh : F (ModularGroup.S • w) = (w:ℂ)^k * F w := by
      rw [modular_S_smul]
      simpa [F,neg_div] using hS w w.2
    rw [hh,mul_comm _ (F _),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ w.ne_zero),mul_one]
  have h₂ : (F ∣[(k:ℤ)] ModularGroup.T) = F := by
    funext w
    rw [SL_slash_apply,ModularGroup.denom_apply,modular_T_smul]
    have h₀ : ModularGroup.T 1 0 = 0 := rfl
    have h₁ : ModularGroup.T 1 1 = 1 := rfl
    simpa [F,add_comm,h₀,h₁] using hT w w.2
  have h₃ : DifferentiableOn ℂ (F ∘ ofComplex) {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.congr (fun z hz => (hf z hz).differentiableWithinAt) ?_
    intro z hz
    simp [F,ofComplex_apply_of_im_pos (z := z) hz]
  let G : CuspForm 𝒮ℒ (k:ℤ) :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨γ,rfl⟩
        exact slash_action_generators_SL2Z h₁ h₂ γ
      holo' := UpperHalfPlane.mdifferentiable_iff.mpr h₃
      zero_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [slash_action_generators_SL2Z h₁ h₂]
        exact hinfty }
  obtain ⟨a,ha,hG⟩ := rank_eq_zero_iff.mp
    (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk : (k:ℤ) < 12)) G
  have hG' : G = 0 := (smul_eq_zero.mp hG).resolve_left ha
  intro z hz
  change G ⟨z,hz⟩ = 0
  rw [hG']
  rfl

end Goldberg.Node
