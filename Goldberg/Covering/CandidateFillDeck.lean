import Goldberg.Definitions.Cover
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! The primitive half-period at the double cusp is not in H₂. -/
noncomputable section
open Set Topology UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus
namespace Goldberg.CandidateFill

theorem upper_dvd {x : Deck} (hx : x ∈ H₂) :
    ∃ M : SL(2, ℤ), (4 : ℤ) ∣ M 0 1 ∧ sl2zToPSL2R M = x.val := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · refine ⟨zeroGenerator^2,by decide,?_⟩
      rw [map_pow]
      rfl
    · obtain rfl : x = oneCuspDeck := hx
      exact ⟨oneGenerator,by decide,rfl⟩
  | one => exact ⟨1,by decide,map_one _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A,hA,eA⟩ := hx
    obtain ⟨B,hB,eB⟩ := hy
    refine ⟨A*B,?_,by rw [map_mul,eA,eB]; rfl⟩
    change (4:ℤ) ∣ (A.val * B.val) 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_left hA _)
  | inv x _ hx =>
    obtain ⟨A,hA,eA⟩ := hx
    refine ⟨A⁻¹,?_,by rw [map_inv,eA]; rfl⟩
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact dvd_neg.mpr hA

theorem half_period_out : zeroCuspDeck ∉ H₂ := by
  intro h
  obtain ⟨X,hx,he⟩ := upper_dvd h
  have hm : (X : PSL(2, ℤ)) = (zeroGenerator : PSL(2, ℤ)) := by
    apply psl2zToPSL2R_injective
    rw [psl2zToPSL2R_mk,psl2zToPSL2R_mk]
    exact he
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hm.symm with rfl | rfl <;>
    revert hx <;> decide

variable {μ : ℝ} {q : ℍ → punctures μ}

theorem half_period_ne (hq : IsQuotientCoveringMap q H₂) (τ : ℍ) :
    q (zeroCuspDeck • τ) ≠ q τ := by
  intro he
  obtain ⟨g,hg⟩ := hq.apply_eq_iff_mem_orbit.mp he
  change g.val • τ = zeroCuspDeck • τ at hg
  have h : g.val = zeroCuspDeck := by
    apply inv_mul_eq_one.mp
    apply gammaTwo_action_free _ τ
    rw [mul_smul, ← hg, inv_smul_smul]
  exact half_period_out (h ▸ g.property)

theorem zero_shift (τ : ℍ) : zeroCuspDeck • τ = (2:ℝ) +ᵥ τ := by
  rw [zeroCuspDeck_smul, ← zpow_natCast, modular_T_zpow_smul]
  norm_num

theorem one_shift (τ : ℍ) :
    oneCuspDeck • (ModularGroup.S • τ) = ModularGroup.S • ((2:ℝ) +ᵥ τ) := by
  rw [oneCuspDeck_smul,mul_smul,inv_smul_smul,mul_smul, ← zeroCuspDeck_smul, zero_shift]

theorem zero_period (hq : IsQuotientCoveringMap q H₂) (τ : ℍ) :
    q ((4:ℝ) +ᵥ τ) = q τ := by
  have h := hq.map_smul (⟨_,double_zero_mem⟩ : H₂) (e := τ)
  change q ((zeroCuspDeck ^ 2) • τ) = q τ at h
  rwa [pow_two,mul_smul,zero_shift,zero_shift,← add_vadd,show (2:ℝ)+2=4 by norm_num] at h

theorem one_period (hq : IsQuotientCoveringMap q H₂) (τ : ℍ) :
    q (ModularGroup.S • ((2:ℝ) +ᵥ τ)) = q (ModularGroup.S • τ) := by
  rw [←one_shift]
  exact hq.map_smul (⟨_,single_one_mem⟩ : H₂)

theorem quarter_nome_neg (τ : ℍ) :
    Function.Periodic.qParam 4 (↑(zeroCuspDeck • τ) : ℂ) =
      -Function.Periodic.qParam 4 (τ:ℂ) := by
  rw [zero_shift, coe_vadd]
  unfold Function.Periodic.qParam
  rw [show 2 * (Real.pi:ℂ) * Complex.I * ((2:ℝ) + (τ:ℂ)) / (↑(4:ℝ)) =
      Real.pi * Complex.I + 2 * Real.pi * Complex.I * (τ:ℂ) / (↑(4:ℝ)) by push_cast; ring,
    Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]

theorem quarter_nome_sq (τ : ℍ) :
    (Function.Periodic.qParam 4 (τ:ℂ))^2 = (cuspNomeDisc τ : ℂ) := by
  rw [cuspNomeDisc_coe, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end Goldberg.CandidateFill
