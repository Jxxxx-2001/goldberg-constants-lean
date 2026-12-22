import Goldberg.Shared.ModularLambdaJ
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.ConjJ
import Goldberg.Chocolate.SourceDiskR17Normalization
import Goldberg.Chocolate.SecondAnnulusWordLength

namespace BelgianChocolate.SecondAnnulus

open Matrix Matrix.ProjectiveSpecialLinearGroup UpperHalfPlane
open BelgianChocolate.FirstAnnulus BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups

theorem reps_eq_or_neg {M N : SL(2, ℤ)} (h : sl2zToPSL2R M = sl2zToPSL2R N) : M = N ∨ M = -N := by
  let D := M * N⁻¹
  have hker : D ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker]
    change sl2zToPSL2R (M * N⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [sl2zToPSL2R_ker, Matrix.SpecialLinearGroup.mem_center_iff] at hker
  obtain ⟨s, hs, hD⟩ := hker
  have hs' : s^2 = 1 := by simpa using hs
  have he : s = 1 ∨ s = -1 := by
    have hz : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · left; omega
    · right; omega
  have hprod : D * N = M := by simp [D, mul_assoc]
  rcases he with rfl | rfl
  · left
    have h : D = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      rw [← hD]; simp
    simpa [h] using hprod.symm
  · right
    have h : D = -1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      rw [← hD, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
      by_cases hi : i = j <;> simp [hi]
    simpa [h] using hprod.symm

/-- The projective centralizer of the positive zero-cusp generator in
the effective level-two group consists of even translations. -/
theorem projective_centralizer_zero {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma 2)
    (hc : Commute (sl2zToPSL2R M) (sl2zToPSL2R zeroGenerator)) :
    ∃ n : ℤ, sl2zToPSL2R M = sl2zToPSL2R (translate n) := by
  have he : sl2zToPSL2R (M * zeroGenerator) =
      sl2zToPSL2R (zeroGenerator * M) := by simpa only [map_mul] using hc.eq
  obtain ⟨_, h02, _, _⟩ := CongruenceSubgroup.Gamma_mem.mp hM
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h02
  rcases reps_eq_or_neg he with h | h
  · have hc₀ : M 1 0 = 0 := by
      have hh := congrArg (fun g : SL(2, ℤ) ↦ g 0 0) h
      change ((↑(M * zeroGenerator) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) =
        ((↑(zeroGenerator * M) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) at hh
      simp only [Matrix.SpecialLinearGroup.coe_mul] at hh
      simp [zeroGenerator, Matrix.mul_apply, Fin.sum_univ_two] at hh; linarith
    have hdiag : M 0 0 = M 1 1 := by
      have hh := congrArg (fun g : SL(2, ℤ) ↦ g 0 1) h
      change ((↑(M * zeroGenerator) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) =
        ((↑(zeroGenerator * M) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) at hh
      simp only [Matrix.SpecialLinearGroup.coe_mul] at hh
      simp [zeroGenerator, Matrix.mul_apply, Fin.sum_univ_two] at hh; linarith
    have hdet := M.det_coe
    rw [Matrix.det_fin_two] at hdet
    change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at hdet
    rw [hc₀, mul_zero, sub_zero, ← hdiag] at hdet
    have hs : M 0 0 = 1 ∨ M 0 0 = -1 := by
      have hz : (M 0 0 - 1) * (M 0 0 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with h | h
      · left; omega
      · right; omega
    rcases hs with hs | hs
    · refine ⟨k, congrArg sl2zToPSL2R ?_⟩
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [translate, hc₀, hs, ← hdiag, hk]
    · refine ⟨-k, ?_⟩
      have he : M = -(translate (-k)) := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        rw [Matrix.SpecialLinearGroup.coe_neg]
        fin_cases i <;> fin_cases j <;> simp [translate, hc₀, hs, ← hdiag, hk]
      rw [he, sl2zToPSL2R_neg]
  · have hc₀ : M 1 0 = 0 := by
      have hh := congrArg (fun g : SL(2, ℤ) ↦ g 1 0) h
      change ((↑(M * zeroGenerator) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) =
        ((↑(-(zeroGenerator * M)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) at hh
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul, Matrix.neg_apply] at hh
      simp [zeroGenerator, Matrix.mul_apply, Fin.sum_univ_two] at hh; linarith
    have hz : M 0 0 = 0 := by
      have hh := congrArg (fun g : SL(2, ℤ) ↦ g 0 0) h
      change ((↑(M * zeroGenerator) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) =
        ((↑(-(zeroGenerator * M)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) at hh
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul, Matrix.neg_apply] at hh
      simp [zeroGenerator, Matrix.mul_apply, Fin.sum_univ_two, hc₀] at hh; linarith
    have hd := M.det_coe
    rw [Matrix.det_fin_two] at hd
    change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at hd; simp [hz, hc₀] at hd

theorem translate_coe_smul (n : ℤ) (z : ℍ) : ((translate n • z : ℍ) : ℂ) = (z : ℂ) + (2*n : ℤ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [translate]

end BelgianChocolate.SecondAnnulus

/-! Signs on the real source diameter and on the modular vertical lines. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set Filter UpperHalfPlane Topology
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus

private theorem re_eq_zero_imp_eq_zero {z : ℂ} (hz : z = star z) (hr : z.re = 0) : z = 0 := by
  have hi := congrArg Complex.im hz
  apply Complex.ext
  · simpa using hr
  · simp at hi ⊢
    linarith

private theorem re_eq_one_imp_eq_one {z : ℂ} (hz : z = star z) (hr : z.re = 1) : z = 1 := by
  have hi := congrArg Complex.im hz
  apply Complex.ext
  · simpa using hr
  · simp at hi ⊢
    linarith

/-- Real symmetry, a positive derivative at the simple zero and the absence
of other real zeros imply the sign required at the marked basepoint. -/
theorem source_negative_at_basepoint {f : ℂ → ℂ} {d : ℝ}
    (hcont : ContinuousOn f (Metric.ball 0 1)) (hzero : f 0 = 0) (hder : HasDerivAt f (d : ℂ) 0) (hd : 0 < d)
    (hreal : ∀ x ∈ Ioo (-1 : ℝ) 0, f (x : ℂ) = star (f (x : ℂ))) (hne : ∀ x ∈ Ioo (-1 : ℝ) 0, f (x : ℂ) ≠ 0) :
    (f (-1/2)).re < 0 := by
  let g : ℝ → ℝ := fun x ↦ (f (x : ℂ)).re
  have hg : HasDerivAt g d 0 := by
    simpa [g] using (show HasDerivAt f (d : ℂ) ((0 : ℝ) : ℂ) from hder).real_of_complex
  have hg₀ : g 0 = 0 := by simp [g,hzero]
  have hsg : ∀ᶠ x in 𝓝[≠] (0:ℝ), 0 < (g x - g 0) / x := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hd)
    simpa [slope_def_field] using h
  have hsg' : ∀ᶠ x in 𝓝[<] (0:ℝ), 0 < g x / x := by
    have hs : Iio (0 : ℝ) ⊆ {0}ᶜ := fun x hx ↦ ne_of_lt hx
    simpa [hg₀] using hsg.filter_mono (nhdsWithin_mono 0 hs)
  have hh : ∀ᶠ x in 𝓝[<] (0:ℝ), (-1/2 : ℝ) < x :=
    (lt_mem_nhds (by norm_num : (-1/2 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hxratio, hxB, hx0⟩ := (hsg'.and (hh.and self_mem_nhdsWithin)).exists
  have hxneg : g x < 0 := by
    have he := (div_pos_iff.mp hxratio)
    rcases he with he | he
    · exact False.elim ((not_lt_of_ge he.2.le) hx0)
    · exact he.1
  by_contra! hb
  have hc : ContinuousOn g (Icc (-1/2 : ℝ) x) := by
    apply Complex.continuous_re.comp_continuousOn
    apply hcont.comp Complex.continuous_ofReal.continuousOn
    intro y hy
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hbase : 0 ≤ g (-1/2) := by simpa [g, Complex.ofReal_div] using hb
  obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc' hxB.le hc ⟨hxneg.le,hbase⟩
  have hyI : y ∈ Ioo (-1:ℝ) 0 := ⟨by linarith [hy.1], hy.2.trans_lt hx0⟩
  exact hne y hyI (re_eq_zero_imp_eq_zero (hreal y hyI) hy0)

/-- Imaginary-axis points are in the interval between the punctures whenever
lambda respects real reflection. The fixed point i supplies the sign. -/
theorem lambda_imaginaryAxis_between (href : ∀ z : ℍ, (z : ℂ).re = 0 → lambdaRatio z = star (lambdaRatio z))
    (z : ℍ) (hz : z.re = 0) :
    0 < (lambdaRatio z).re ∧ (lambdaRatio z).re < 1 := by
  let u : ℝ → ℍ := fun y ↦ ofComplex (⟨0,y⟩ : ℂ)
  let g : ℝ → ℝ := fun y ↦ (lambdaRatio (u y)).re
  have hu {y : ℝ} (hy : 0 < y) : u y = ⟨⟨0,y⟩,hy⟩ := by simp [u,ofComplex_apply_of_im_pos,hy]
  have hGu : ContinuousOn g (Ioi (0 : ℝ)) := by
    have hu' : ContinuousOn u (Ioi (0 : ℝ)) := by
      convert UpperHalfPlane.continuousOn_ofComplex_I_mul using 2 with y
      apply congrArg UpperHalfPlane.ofComplex
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    exact Complex.continuous_re.comp_continuousOn
      (lambdaRatio_mdifferentiable.continuous.comp_continuousOn hu')
  have hg1 : g 1 = (1/2:ℝ) := by
    have hS : ModularGroup.S • (UpperHalfPlane.I) = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [ModularGroup.coe_S_smul]; simp [UpperHalfPlane.coe_I, Complex.div_I]
    have h := lambdaRatio_S UpperHalfPlane.I
    rw [hS] at h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.one_re] at h'
    have hu1 : u 1 = UpperHalfPlane.I := by
      rw [hu zero_lt_one]; rfl
    dsimp [g]
    rw [hu1]; linarith
  have havo (y : ℝ) (hy : 0 < y) : g y ≠ 0 ∧ g y ≠ 1 := by
    have hR : ((u y : ℍ) : ℂ).re = 0 := by rw [hu hy]
    exact ⟨fun he ↦ lambdaRatio_ne_zero _ (re_eq_zero_imp_eq_zero (href _ hR) he),
      fun he ↦ lambdaRatio_ne_one _ (re_eq_one_imp_eq_one (href _ hR) he)⟩
  have hU : u z.im = z := by
    rw [hu z.im_pos]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact hz.symm
    · rfl
  have hgz : g z.im = (lambdaRatio z).re := by dsimp [g]; rw [hU]
  rw [← hgz]
  have hC : IsPreconnected (g '' Ioi (0:ℝ)) := (ordConnected_Ioi.isPreconnected).image g hGu
  have hord := hC.ordConnected
  have hm1 : (1/2:ℝ) ∈ g '' Ioi (0:ℝ) := ⟨1, by norm_num, hg1⟩
  have hmz : g z.im ∈ g '' Ioi (0:ℝ) := ⟨z.im,z.im_pos,rfl⟩
  constructor
  · by_contra! hn
    have h00 : (0:ℝ) ∈ g '' Ioi (0:ℝ) := hord.out hmz hm1 ⟨hn, by norm_num⟩
    obtain ⟨x,hx,he⟩ := h00
    exact (havo x hx).1 he
  · by_contra! hn
    have h11 : (1:ℝ) ∈ g '' Ioi (0:ℝ) := hord.out hm1 hmz ⟨by norm_num,hn⟩
    obtain ⟨x,hx,he⟩ := h11
    exact (havo x hx).2 he

/-- The even translates of the imaginary axis cannot give a negative modular lambda value. -/
theorem reflection_index_odd_of_negative (z : ℍ) (n : ℤ)
    (hz : z.re = n) (hneg : (lambdaRatio z).re < 0) : Odd n := by
  have haxis (w : ℍ) (hw : (w : ℂ).re = 0) : lambdaRatio w = star (lambdaRatio w) := by
    have h : UpperHalfPlane.J • w = w := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_J_smul]
      apply Complex.ext
      · change -(w : ℂ).re = (w : ℂ).re
        rw [hw, neg_zero]
      · simp
    change lambdaRatio w = starRingEnd ℂ (lambdaRatio w)
    simpa only [h] using BelgianChocolate.ModularLambdaReflection.lambdaRatio_J w
  by_contra hn
  have he := Int.not_odd_iff_even.mp hn
  obtain ⟨k, hk⟩ := he
  let w : ℍ := ⟨⟨0,z.im⟩, z.im_pos⟩
  have hw : translate k • w = z := by
    apply UpperHalfPlane.ext
    rw [translate_coe_smul]
    apply Complex.ext
    · rw [Complex.add_re, Complex.intCast_re]
      change (0 : ℝ) + (↑(2 * k) : ℝ) = z.re
      rw [zero_add, hz]
      exact_mod_cast (show 2 * k = n by omega)
    · simp [w]
  have hl := lambdaRatio_gammaTwo (translate_mem_gammaTwo k) w
  rw [hw] at hl
  have hpos := (lambda_imaginaryAxis_between haxis w rfl).1
  rw [← hl] at hpos; exact (not_lt_of_ge hpos.le) hneg

end BelgianChocolate.SecondAnnulus

namespace BelgianChocolate.SecondAnnulusReflection

open Complex UpperHalfPlane Filter Set Topology
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.ModularLambdaReflection BelgianChocolate.FirstAnnulus
open TauCeti.UpperHalfPlane
open scoped MatrixGroups

private theorem pslConjJ_sl2z (M : SL(2, ℤ)) :
    pslConjJ (sl2zToPSL2R M) = sl2zToPSL2R (Matrix.SpecialLinearGroup.conjJ M) := by
  simp only [sl2zToPSL2R_apply, pslConjJ_mk]
  congr 1
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · change -((M 0 1 : ℤ) : ℝ) = ((-(M 0 1) : ℤ) : ℝ)
    simp only [Int.cast_neg]
  · change -((M 1 0 : ℤ) : ℝ) = ((-(M 1 0) : ℤ) : ℝ)
    simp only [Int.cast_neg]
  · rfl

private theorem conjJ_zero : Matrix.SpecialLinearGroup.conjJ zeroGenerator = zeroGenerator⁻¹ := by decide

private theorem conjJ_one : Matrix.SpecialLinearGroup.conjJ oneGenerator = oneGenerator⁻¹ := by decide

/-- Standard reflection reverses the actual zero-cusp deck generator. -/
theorem pslConjJ_zeroCuspDeck :
    pslConjJ (zeroCuspDeck : PSL(2, ℝ)) = ((zeroCuspDeck⁻¹ : gammaTwoProjective) : PSL(2, ℝ)) := by
  change pslConjJ (sl2zToPSL2R zeroGenerator) = (sl2zToPSL2R zeroGenerator)⁻¹
  rw [pslConjJ_sl2z, conjJ_zero, map_inv]

/-- Standard reflection reverses the actual one-cusp deck generator. -/
theorem pslConjJ_oneCuspDeck :
    pslConjJ (oneCuspDeck : PSL(2, ℝ)) = ((oneCuspDeck⁻¹ : gammaTwoProjective) : PSL(2, ℝ)) := by
  change pslConjJ (sl2zToPSL2R oneGenerator) = (sl2zToPSL2R oneGenerator)⁻¹
  rw [pslConjJ_sl2z, conjJ_one, map_inv]

theorem J_zeroCuspDeck (τ : ℍ) : J • (zeroCuspDeck • τ) = zeroCuspDeck⁻¹ • (J • τ) := by
  change J • ((zeroCuspDeck : PSL(2, ℝ)) • τ) = ((zeroCuspDeck⁻¹ : gammaTwoProjective) : PSL(2, ℝ)) • (J • τ)
  rw [J_smul_smul, pslConjJ_zeroCuspDeck]

theorem J_oneCuspDeck (τ : ℍ) : J • (oneCuspDeck • τ) = oneCuspDeck⁻¹ • (J • τ) := by
  change J • ((oneCuspDeck : PSL(2, ℝ)) • τ) = ((oneCuspDeck⁻¹ : gammaTwoProjective) : PSL(2, ℝ)) • (J • τ)
  rw [J_smul_smul, pslConjJ_oneCuspDeck]

/-- Reversing a loop inverts its deck label at the same initial lift. -/
theorem monodromy_inverse_label {b : ({0,1}ᶜ : Set ℂ)} (α : Path b b)
    (e : lambdaPunctured ⁻¹' {b}) (d : gammaTwoProjective)
    (hα : lambdaPunctured_isCoveringMap.monodromy (.mk α) e =
      lambdaPunctured_quotientCovering.toPermFiber b d e) :
    lambdaPunctured_isCoveringMap.monodromy (.mk α.symm) e =
      lambdaPunctured_quotientCovering.toPermFiber b d⁻¹ e := by
  let hc := lambdaPunctured_isCoveringMap
  let hp := lambdaPunctured_quotientCovering
  have hcancel : hc.monodromy (.mk α.symm) (hc.monodromy (.mk α) e) = e := by
    rw [Path.Homotopic.Quotient.mk_symm, ← hc.monodromy_trans_apply,
      Path.Homotopic.Quotient.trans_symm, hc.monodromy_refl]
    rfl
  rw [hα, hp.monodromy_toPermFiber] at hcancel
  have hh := congrArg (hp.toPermFiber b d⁻¹) hcancel
  have hleft : hp.toPermFiber b d⁻¹
      (hp.toPermFiber b d (hc.monodromy (.mk α.symm) e)) = hc.monodromy (.mk α.symm) e := by
    change ((hp.toPermFiber b d⁻¹) * (hp.toPermFiber b d)) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  exact hleft.symm.trans hh

/-- Anti-equivariance of a known deck map turns pointwise reflection of the
actual loop into its conjugated inverse label. -/
theorem reflected_label_of_anti_equiv {b : ({0,1}ᶜ : Set ℂ)}
    (α β : Path b b) (e : lambdaPunctured ⁻¹' {b}) (g d : gammaTwoProjective)
    (hfix : deckReflection g (e : ℍ) = (e : ℍ)) (hanti : ∀ τ : ℍ, J • (d • τ) = d⁻¹ • (J • τ))
    (hβ : ∀ u, (β u : ℂ) = (starRingEnd ℂ) (α u : ℂ)) (hα : lambdaPunctured_isCoveringMap.monodromy (.mk α) e =
      lambdaPunctured_quotientCovering.toPermFiber b d e) :
    lambdaPunctured_isCoveringMap.monodromy (.mk β) e =
      lambdaPunctured_quotientCovering.toPermFiber b (g * d⁻¹ * g⁻¹) e := by
  apply Subtype.ext
  have hmono := reflected_loop_monodromy α β e g hfix hβ
  have hval : (lambdaPunctured_isCoveringMap.monodromy (.mk α) e : ℍ) = d • (e : ℍ) := congrArg Subtype.val hα
  rw [hmono, hval]
  change g • (J • (d • (e : ℍ))) = (g * d⁻¹ * g⁻¹) • (e : ℍ)
  rw [hanti]
  calc
    g • (d⁻¹ • (J • (e : ℍ))) = (g * d⁻¹ * g⁻¹) • (g • (J • (e : ℍ))) := by simp only [mul_smul, inv_smul_smul]
    _ = (g * d⁻¹ * g⁻¹) • (e : ℍ) := congrArg (fun z => (g * d⁻¹ * g⁻¹) • z) hfix

/-- The zero-loop reflection relation forces the correcting deck map to
centralize the normalized zero-cusp generator. -/
theorem correction_commutes_zero {b : ({0,1}ᶜ : Set ℂ)}
    (α β : Path b b) (e : lambdaPunctured ⁻¹' {b}) (g : gammaTwoProjective)
    (hfix : deckReflection g (e : ℍ) = (e : ℍ)) (hβ : ∀ u, (β u : ℂ) = (starRingEnd ℂ) (α u : ℂ))
    (hinverse : β.Homotopic α.symm) (hα : lambdaPunctured_isCoveringMap.monodromy (.mk α) e =
      lambdaPunctured_quotientCovering.toPermFiber b zeroCuspDeck e) :
    Commute g zeroCuspDeck := by
  have href := reflected_label_of_anti_equiv α β e g zeroCuspDeck hfix J_zeroCuspDeck hβ hα
  rw [Path.Homotopic.Quotient.eq.mpr hinverse] at href
  have hinv := monodromy_inverse_label α e zeroCuspDeck hα
  have hlabels := lambdaPunctured_quotientCovering.toPermFiber_ext b e (href.symm.trans hinv)
  have hh := congrArg (fun d => d * g) hlabels
  have hcomm : Commute g zeroCuspDeck⁻¹ := by
    change g * zeroCuspDeck⁻¹ = zeroCuspDeck⁻¹ * g
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  simpa only [inv_inv] using hcomm.inv_right

/-- The reflected plus-loop determines the third marked label. The real
competitor's reflection and the source loop homotopy remain explicit inputs;
the desired third label is a conclusion, not an assumption. -/
theorem third_label_of_reflection {b : ({0,1}ᶜ : Set ℂ)}
    (α β δ : Path b b) (e : lambdaPunctured ⁻¹' {b}) (g : gammaTwoProjective)
    (hfix : deckReflection g (e : ℍ) = (e : ℍ)) (hβ : ∀ u, (β u : ℂ) = (starRingEnd ℂ) (α u : ℂ))
    (hinverse : β.Homotopic δ.symm) (hα : lambdaPunctured_isCoveringMap.monodromy (.mk α) e =
      lambdaPunctured_quotientCovering.toPermFiber b oneCuspDeck e) :
    lambdaPunctured_isCoveringMap.monodromy (.mk δ) e =
      lambdaPunctured_quotientCovering.toPermFiber b (g * oneCuspDeck * g⁻¹) e := by
  have href := reflected_label_of_anti_equiv α β e g oneCuspDeck hfix J_oneCuspDeck hβ hα
  rw [Path.Homotopic.Quotient.eq.mpr hinverse] at href
  have hinv := monodromy_inverse_label δ.symm e (g * oneCuspDeck⁻¹ * g⁻¹) href
  simpa only [Path.symm_symm, mul_inv_rev, inv_inv, mul_assoc] using hinv

end BelgianChocolate.SecondAnnulusReflection

/-! The actual real-symmetric disk competitor gives a fixing reflection and
all three marked monodromies at the same normalized lift. -/
namespace BelgianChocolate.SecondAnnulusReflection

open Complex Metric Set Topology UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.ModularLambdaReflection
open BelgianChocolate.SourceDiskPaths
open scoped MatrixGroups ComplexConjugate

/-- The R17-normalized common lift of the actual disk competitor has a fixing
reflection whose correction centralizes the zero generator, and whose
conjugate of the one generator is the actual third peripheral label. -/
theorem r17_real_competitor_reflection_labels {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    (hreal : ∀ z ∈ ball (0 : ℂ) 1, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) :
    ∃ (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')}) (g : gammaTwoProjective),
      deckReflection g (e : ℍ) = (e : ℍ) ∧ Commute g zeroCuspDeck ∧ lambdaPunctured_isCoveringMap.monodromy
        (.mk ((sourceGammaZero ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e ∧
      lambdaPunctured_isCoveringMap.monodromy
        (.mk ((sourceGammaPlus ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ oneCuspDeck e ∧
      lambdaPunctured_isCoveringMap.monodromy
        (.mk ((sourceGammaMinus ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ (g * oneCuspDeck * g⁻¹) e := by
  let b := sourceMap hf (sourceBasepoint ht ht')
  have hbase : (b : ℂ) = (starRingEnd ℂ) (b : ℂ) := by
    simpa only [Path.source] using
      reflected_source_image_apply ht ht' hf hreal (sourceGammaZero ht ht') (0 : unitInterval)
  have hb : (b : ℂ).im = 0 := by
    have h := congrArg Complex.im hbase
    simp only [Complex.conj_im] at h; linarith
  obtain ⟨e, hzero, hplus⟩ := r17_source_common_lift ht ht' hf
  obtain ⟨g, hfix⟩ := exists_deckReflection_fixed hb e
  refine ⟨e, g, hfix, ?_, hzero, hplus, ?_⟩
  · apply correction_commutes_zero
      ((sourceGammaZero ht ht').map (sourceMap hf).continuous)
      ((reflectSourceLoop ht ht' (sourceGammaZero ht ht')).map (sourceMap hf).continuous)
      e g hfix
    · exact reflected_source_image_apply ht ht' hf hreal (sourceGammaZero ht ht')
    · simpa only [← Path.map_symm] using (sourceReflection_gammaZero ht ht').map (sourceMap hf)
    · exact hzero
  · apply third_label_of_reflection
      ((sourceGammaPlus ht ht').map (sourceMap hf).continuous)
      ((reflectSourceLoop ht ht' (sourceGammaPlus ht ht')).map (sourceMap hf).continuous)
      ((sourceGammaMinus ht ht').map (sourceMap hf).continuous) e g hfix
    · exact reflected_source_image_apply ht ht' hf hreal (sourceGammaPlus ht ht')
    · simpa only [← Path.map_symm] using (sourceReflection_gammaPlus ht ht').map (sourceMap hf)
    · exact hplus

end BelgianChocolate.SecondAnnulusReflection

/-! The actual disk competitor has common markings determined by the two annuli. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set Metric UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open BelgianChocolate.FirstAnnulus BelgianChocolate.ModularLambdaRatio BelgianChocolate.ModularLambdaReflection
open BelgianChocolate.SourceDiskPaths
open scoped MatrixGroups

/-- An effective deck reflection centralizing the zero cusp fixes only the
vertical line with real part equal to its translation index. -/
theorem reflection_translation_index (g : gammaTwoProjective) (e : ℍ)
    (hfix : deckReflection g e = e) (hcomm : Commute g zeroCuspDeck) :
    ∃ n : ℤ, g = congruenceLabel (translate n) (translate_mem_gammaTwo n) ∧
      e.re = (n : ℝ) ∧ g * oneCuspDeck * g⁻¹ = reflectedDeck n := by
  obtain ⟨M, hM, hproj⟩ := g.property
  have hc : Commute (sl2zToPSL2R M) (sl2zToPSL2R zeroGenerator) := by
    rw [hproj]; exact congrArg Subtype.val hcomm.eq
  obtain ⟨n, hn⟩ := projective_centralizer_zero hM hc
  have hg : g = congruenceLabel (translate n) (translate_mem_gammaTwo n) := Subtype.ext (hproj.symm.trans hn)
  have h : (translate n) • (J • e) = e := by
    change g • (J • e) = e at hfix
    rw [hg] at hfix
    change sl2zToPSL2R (translate n) • (J • e) = e at hfix
    rwa [UpperHalfPlane.sl2zToPSL2R_smul] at hfix
  refine ⟨n, hg, ?_, ?_⟩
  · have hre := congrArg (fun x : ℍ ↦ (x : ℂ).re) h
    change ((↑((translate n) • (J • e) : ℍ) : ℂ)).re = (e : ℂ).re at hre
    rw [translate_coe_smul, Complex.add_re, Complex.intCast_re, UpperHalfPlane.coe_J_smul] at hre
    have hre' : -(e : ℂ).re + (↑(2 * n) : ℝ) = (e : ℂ).re := by simpa using hre
    push_cast at hre'
    change (e : ℂ).re = _; linarith
  · rw [hg]
    apply Subtype.ext
    change sl2zToPSL2R (translate n) * sl2zToPSL2R oneGenerator *
      (sl2zToPSL2R (translate n))⁻¹ = sl2zToPSL2R (reflectedGenerator n)
    simp only [reflectedGenerator, map_mul, map_inv]

theorem competitor_negative_at_basepoint {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    (hreal : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {d : ℝ} (hder : HasDerivAt f (d : ℂ) 0) (hd : 0 < d) :
    (f (-1/2)).re < 0 := by
  have hm (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 0) : (x : ℂ) ∈ sourceDisk t := by
    have h₀ : (x : ℂ) ≠ 0 := by exact_mod_cast hx.2.ne
    have hp : (x : ℂ) ≠ (t : ℂ) * Complex.I := by
      intro h
      have he := congrArg Complex.im h
      simp at he; linarith
    have hm : (x : ℂ) ≠ -(t : ℂ) * Complex.I := by
      intro h
      have he := congrArg Complex.im h
      simp at he; linarith
    have hn : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨hx.1, hx.2.trans zero_lt_one⟩
    exact ⟨hn, h₀, hp, hm⟩
  apply source_negative_at_basepoint hf.holomorphic.continuousOn hf.zero_value hder hd
  · intro x hx
    have he := hreal (x : ℂ) (mem_ball_zero_iff.mpr (hm x hx).1)
    simpa using he
  · intro x hx
    have he := hf.avoids (hm x hx)
    intro h
    apply he
    rw [h]; exact mem_insert _ _

/-- A normalized original disk competitor has an actual common lift whose
real part is one. Both annuli determine labels of loops in the source disk. -/
theorem r19_source_common_lift {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    (hreal : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {d : ℝ} (hder : HasDerivAt f (d : ℂ) 0) (hd : 0 < d) :
    ∃ e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')}, (e : ℍ).re = 1 ∧
      lambdaPunctured_isCoveringMap.monodromy
        (.mk ((sourceGammaZero ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e ∧
      lambdaPunctured_isCoveringMap.monodromy
        (.mk ((sourceGammaPlus ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ oneCuspDeck e ∧
      lambdaPunctured_isCoveringMap.monodromy
        (.mk ((sourceGammaMinus ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ (reflectedDeck 1) e := by
  obtain ⟨e, g, hfix, hcomm, hzero, hplus, hminus⟩ :=
    BelgianChocolate.SecondAnnulusReflection.r17_real_competitor_reflection_labels ht ht' hf hreal
  obtain ⟨n, _, hre, htlabel⟩ := reflection_translation_index g (e : ℍ) hfix hcomm
  have hval : lambdaRatio (e : ℍ) = f (-1/2) := by
    calc
      lambdaRatio (e : ℍ) = (sourceMap hf (sourceBasepoint ht ht') : ℂ) := congrArg Subtype.val e.property
      _ = f (-1/2) := congrArg f (sourceBasepoint_coe ht ht')
  have hodd : Odd n := reflection_index_odd_of_negative _ n hre
    (hval ▸ competitor_negative_at_basepoint ht hf hreal hder hd)
  rw [htlabel] at hminus
  have h1 : n = 1 := by
    rw [source_image_zero_eq_normalized] at hzero
    rw [source_image_plus_eq_normalized] at hplus
    rw [source_image_minus_eq_normalized] at hminus
    exact r19_one_of_three_peripheral_labels ht ht'
      ((normalized_differentiableOn ht hf).mono fun _ hz ↦ mem_ball_zero_iff.mpr hz.1)
      (normalized_mapsTo ht hf) e hodd hminus hzero hplus
  subst n
  exact ⟨e, by simpa using hre, hzero, hplus, hminus⟩

end BelgianChocolate.SecondAnnulus
