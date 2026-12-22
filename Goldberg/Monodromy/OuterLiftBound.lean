import Goldberg.Monodromy.OuterLift
import Goldberg.Monodromy.OuterLiftMatrix

/-! Matrix bound on an equivariant strip, valid without a congruence hypothesis. -/
noncomputable section
namespace Goldberg.Outer
open UpperHalfPlane Set
open scoped MatrixGroups

abbrev tr (g : SL(2,ℤ)) := Matrix.trace (↑g : Matrix (Fin 2) (Fin 2) ℤ)
def halfTrace (g : SL(2,ℤ)) : ℝ := |(tr g : ℝ)| / 2

theorem lower_left_nonzero (g : SL(2,ℤ)) (hK : 1 < halfTrace g) : g 1 0 ≠ 0 := by
  intro hc
  have hd := g.det_coe
  rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hd
  unfold halfTrace tr at hK
  rw [Matrix.trace_fin_two] at hK
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    rw [hx,hy] at hK <;> norm_num at hK

theorem annulus_of_matrix {F : ℂ → ℂ}
    (hf : ∀ z ∈ strip, DifferentiableAt ℂ F z)
    (hm : ∀ z ∈ strip, 0 < (F z).im)
    {g : SL(2,ℤ)}
    (he : ∀ z, ∀ hz : z ∈ strip, F (z + period) =
      (↑(g • (⟨F z,hm z hz⟩ : ℍ)) : ℂ))
    (hK : 1 < halfTrace g) : AnnulusLift (halfTrace g) := by
  have hc : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast lower_left_nonzero g hK
  have hd : (g 0 0 : ℝ)*g 1 1 - g 0 1*(g 1 0 : ℝ) = 1 := by
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  obtain ⟨p,q,ht,hpq,hp,hne⟩ := eigenvalues (T := (g 0 0 : ℝ) + g 1 1) hK
    (by unfold halfTrace tr; rw [Matrix.trace_fin_two, Int.cast_add]; ring)
  apply annulus_of_dilation (F := conjugacy (g 1 0) (g 1 1) p q ∘ F) hK
  · intro z hz
    exact (conjugacy_holo hc _ _ _ (hm z hz)).comp z (hf z hz)
  · intro z hz
    exact conjugacy_pos hc _ hne (hm z hz)
  · intro z hz
    change conjugacy _ _ _ _ (F (z + period)) = _ * conjugacy _ _ _ _ (F z)
    rw [←hp]
    apply conjugacy_action hc hd ht hpq (hm z hz) (hm _ ((strip_add_iff z).mpr hz))
    rw [he z hz, coe_specialLinearGroup_apply]
    simp

open Real in
theorem cutoff_fifteen {K : ℝ} (hk : 7.5 ≤ K) : 0.0255 < innerRadius K := by
  have he : exp 2.7 < 14.92 := by
    have h := exp_bound' (x := 0.7) (by norm_num) (by norm_num) (by decide : 0 < 6)
    norm_num [Nat.factorial,Finset.sum_range_succ] at h
    rw [show (2.7:ℝ) = 1+1+0.7 by norm_num, exp_add, exp_add]
    have h₁ : exp 1 ≤ 2.718282 := by linarith [exp_one_lt_d9]
    have h₂ : exp 0.7 ≤ 2.014 := by linarith
    exact (mul_le_mul (mul_self_le_mul_self (exp_pos 1).le h₁) h₂ (exp_pos _).le
      (by norm_num)).trans_lt (by norm_num)
  have ha : 2.7 ≤ arcosh K := by
    refine le_trans ?_ ((arcosh_le_arcosh (by norm_num : (0:ℝ)<7.5) (by linarith)).mpr hk)
    rw [← exp_le_exp, exp_arcosh (by norm_num : (1:ℝ) ≤ 7.5)]
    have h : 7.42 ≤ √((7.5:ℝ)^2-1) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact he.le.trans ((by norm_num : (14.92:ℝ) ≤ 7.5+7.42).trans (add_le_add le_rfl h))
  apply radius_test
  apply (div_le_iff₀ (by linarith : 0 < arcosh K)).mpr
  nlinarith [pi_lt_d4,pi_pos]

theorem matrix_trace_bound {g : SL(2,ℤ)} (h : 1 < halfTrace g → AnnulusLift (halfTrace g)) :
    |tr g| ≤ 14 := by
  by_contra! hn
  have htr : (15 : ℤ) ≤ |tr g| := by omega
  have hK : 7.5 ≤ halfTrace g := by
    have htr' : (15 : ℝ) ≤ |(tr g : ℝ)| := by exact_mod_cast htr
    unfold halfTrace
    linarith
  obtain ⟨L,hL,hG⟩ := h (by linarith)
  exact (cutoff_fifteen hK).not_ge (Annular.innerRadius_le_of_lift (by norm_num)
    (by norm_num) (Real.exp_pos _) hL hG)

end Goldberg.Outer
