import Goldberg.Shared.ModularLambdaCuspCover
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic
import Goldberg.Chocolate.ComparisonGraph
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.Topology.Homotopy.Monodromy.Basic
import Mathlib.Analysis.Convex.PathConnected
import Goldberg.Shared.ModularLambdaCuspLabels
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Analytic.CPolynomialDef

/-! Holomorphicity and removable singularities of lifts to the cusp disk. -/

namespace BelgianChocolate.ModularLambdaRatio

open Complex Metric Set Filter Topology

/-- The covering on the punctured disk has no critical points. -/
theorem cuspU_deriv_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (h₀ : w ≠ 0) : deriv cuspU w ≠ 0 := by
  let W : PuncturedUnitDisc := ⟨w, hw, h₀⟩
  have hout : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hin : IsOpen {z : ℂ | ‖z‖ < 1 ∧ z ≠ 0} := hout.inter isClosed_singleton.isOpen_compl
  have ha := cuspU_differentiableOn.analyticOnNhd hout w hw
  obtain ⟨N, hN, hW, hU⟩ := cuspUPunctured_isCoveringMap.isLocalHomeomorph.isLocallyInjective W
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
  refine ⟨Subtype.val '' N, hin.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (hN.mem_nhds hW), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  exact congrArg Subtype.val (hU hx hy (Subtype.ext he))

/-- A continuous lift of a holomorphic map through U is holomorphic wherever
the lift remains in the punctured unit disk. -/
theorem cuspLift_differentiableOn {D : Set ℂ} (hD : IsOpen D) {f φ : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hφ : ContinuousOn φ D) (hmap : ∀ z ∈ D, ‖φ z‖ < 1 ∧ φ z ≠ 0)
    (hcomp : ∀ z ∈ D, cuspU (φ z) = f z) :
    DifferentiableOn ℂ φ D := by
  intro z hz
  have hnh := hD.mem_nhds hz
  have hU := (cuspU_differentiableOn.differentiableAt
    ((isOpen_lt continuous_norm continuous_const).mem_nhds (hmap z hz).1)).hasDerivAt
  have hfd := (hf.differentiableAt hnh).hasDerivAt
  exact (HasDerivAt.of_comp_left ((hφ z hz).continuousAt hnh) hU hfd
    (cuspU_deriv_ne_zero (hmap z hz).1 (hmap z hz).2)
    (Filter.mem_of_superset hnh hcomp)).differentiableAt.differentiableWithinAt

/-- A holomorphic cusp lift on a punctured open connected domain of a simple
preimage of one extends there, with a simple zero and derivative divided by
the derivative of U at the cusp. -/
theorem cuspLift_fill {f φ : ℂ → ℂ} {p d : ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hp : p ∈ D) (hφ : DifferentiableOn ℂ φ (D \ {p}))
    (hmap : ∀ z ∈ D \ {p}, ‖φ z‖ < 1) (hcomp : ∀ z ∈ D \ {p}, cuspU (φ z) = f z)
    (hf₀ : f p = 1) (hder : HasDerivAt f d p) (hd : d ≠ 0) :
    ∃ Ψ : ℂ → ℂ, EqOn Ψ φ (D \ {p}) ∧ DifferentiableOn ℂ Ψ (D) ∧ (∀ z ∈ D, ‖Ψ z‖ < 1) ∧
      (∀ z ∈ D, cuspU (Ψ z) = f z) ∧ Ψ p = 0 ∧ HasDerivAt Ψ (d / 16) p ∧ d / 16 ≠ 0 := by
  classical
  let Ψ : ℂ → ℂ := Function.update φ p (limUnder (𝓝[≠] p) φ)
  have hb : BddAbove (norm ∘ φ '' (D \ {p})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hmap z hz).le
  have hcont : DifferentiableOn ℂ Ψ (D) := differentiableOn_update_limUnder_of_bddAbove (hD.mem_nhds hp) hφ hb
  have hΨ : EqOn Ψ φ (D \ {p}) := by
    intro z hz
    exact Function.update_of_ne hz.2 ..
  have hlim : Tendsto Ψ (𝓝[≠] p) (𝓝 (Ψ p)) :=
    (hcont.differentiableAt (hD.mem_nhds hp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ z in 𝓝 p, z ∈ D := hD.mem_nhds hp
  have hb' : ∀ᶠ z in 𝓝[≠] p, z ∈ D \ {p} := (hball.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hn : ‖Ψ p‖ ≤ 1 := le_of_tendsto hlim.norm (hb'.mono fun z hz ↦ (hΨ hz).symm ▸ (hmap z hz).le)
  have hn' : ‖Ψ p‖ < 1 := by
    by_contra! he
    have heq : ‖Ψ p‖ = 1 := le_antisymm hn he
    have hmax : IsMaxOn (norm ∘ Ψ) (D) p := by
      intro z hz
      change ‖Ψ z‖ ≤ ‖Ψ p‖
      by_cases hz' : z = p
      · rw [hz']
      · rw [heq, hΨ ⟨hz,hz'⟩]
        exact (hmap z ⟨hz,hz'⟩).le
    have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hconn hD hcont hp hmax
    obtain ⟨z, hz, hzp⟩ := hb'.exists
    have hv := hconst hz
    change ‖Ψ z‖ = ‖Ψ p‖ at hv
    rw [heq, hΨ ⟨hz,hzp⟩] at hv; exact (hmap z ⟨hz,hzp⟩).ne hv
  have hUcont : ContinuousAt cuspU (Ψ p) := (cuspU_differentiableOn.differentiableAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hn')).continuousAt
  have hevent : (fun z ↦ cuspU (Ψ z)) =ᶠ[𝓝[≠] p] f := hb'.mono fun z hz ↦ by
      change cuspU (Ψ z) = f z
      rw [hΨ hz, hcomp z hz]
  have hfirst := hUcont.tendsto.comp hlim
  have hsecond := hder.continuousAt.tendsto.mono_left (show 𝓝[≠] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  have hUp : cuspU (Ψ p) = 1 := (tendsto_nhds_unique hfirst (hsecond.congr' hevent.symm)).trans hf₀
  have hzero := (cuspU_eq_one_iff hn').mp hUp
  have hcom : ∀ z ∈ D, cuspU (Ψ z) = f z := by
    intro z hz
    by_cases h : z = p
    · simpa [h,hf₀] using hUp
    · rw [hΨ ⟨hz,h⟩, hcomp z ⟨hz,h⟩]
  have hΨder : HasDerivAt Ψ (deriv Ψ p) p := (hcont.differentiableAt (hD.mem_nhds hp)).hasDerivAt
  have hUD : HasDerivAt cuspU (16 : ℂ) (Ψ p) := hzero.symm ▸ cuspU_hasDerivAt_zero
  have hdcomp : HasDerivAt (cuspU ∘ Ψ) (16 * deriv Ψ p) p := hUD.comp p hΨder
  have hzder : 16 * deriv Ψ p = d := ((hdcomp.congr_of_eventuallyEq
      (hball.mono fun z hz ↦ (hcom z hz).symm))).unique hder
  have hder' : deriv Ψ p = d / 16 := by linear_combination hzder / 16
  refine ⟨Ψ,hΨ,hcont,?_,hcom,hzero,hder' ▸ hΨder,div_ne_zero hd (by norm_num)⟩
  intro z hz
  by_cases h : z = p
  · simpa [h] using hn'
  · rw [hΨ ⟨hz,h⟩]
    exact hmap z ⟨hz,h⟩

/-- Turn a continuous lift through the actual punctured cusp covering into
a holomorphic filled lift on the same open preconnected set. -/
theorem cuspLift_fill_continuous {D : Set ℂ} {f : ℂ → ℂ} {p d : ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hp : p ∈ D) (hf : DifferentiableOn ℂ f D)
    (F : C(↥(D \ {p}), PuncturedUnitDisc)) (hF : ∀ z : ↥(D \ {p}), (cuspUPunctured (F z) : ℂ) = f z)
    (hf₀ : f p = 1) (hder : HasDerivAt f d p) (hd : d ≠ 0) :
    ∃ Ψ : ℂ → ℂ, (∀ z : ↥(D \ {p}), Ψ z = (F z : ℂ)) ∧ DifferentiableOn ℂ Ψ D ∧ (∀ z ∈ D, ‖Ψ z‖ < 1) ∧
      (∀ z ∈ D, cuspU (Ψ z) = f z) ∧ Ψ p = 0 ∧ HasDerivAt Ψ (d / 16) p ∧ d / 16 ≠ 0 := by
  classical
  let φ : ℂ → ℂ := fun z ↦ if hz : z ∈ D \ {p} then (F ⟨z, hz⟩ : ℂ) else 0
  have hφ (z) (hz : z ∈ D \ {p}) : φ z = (F ⟨z,hz⟩ : ℂ) := by simp only [φ, dite_eq_left hz]
  have hcont : ContinuousOn φ (D \ {p}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr fun z ↦ (hφ z z.property).symm
  have hmap (z) (hz : z ∈ D \ {p}) : ‖φ z‖ < 1 ∧ φ z ≠ 0 := by
    rw [hφ z hz]; exact (F ⟨z, hz⟩).property
  have hcomp (z) (hz : z ∈ D \ {p}) : cuspU (φ z) = f z := by
    rw [hφ z hz, ← cuspUPunctured_coe]; exact hF ⟨z, hz⟩
  have hh := cuspLift_differentiableOn (hD.sdiff isClosed_singleton) (hf.mono sdiff_subset) hcont hmap hcomp
  obtain ⟨Ψ, hEq, hDiff, hnorm, hU, hzero, hder', hne⟩ :=
    cuspLift_fill hD hconn hp hh (fun z hz ↦ (hmap z hz).1) hcomp hf₀ hder hd
  exact ⟨Ψ, fun z ↦ (hEq z.property).trans (hφ z z.property), hDiff, hnorm, hU, hzero, hder', hne⟩

end BelgianChocolate.ModularLambdaRatio

section ModularLambdaCuspMarked

/-! Compatibility of the analytic cusp filling with the marked coordinate. -/

open UpperHalfPlane
open scoped MatrixGroups

namespace BelgianChocolate.ModularLambdaRatio
/-- The marked cusp coordinate is the negative nome in the inverted chart. -/
theorem markedCusp_eq_neg_nome (τ : ℍ) : BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ) =
      -(cuspNomeDisc (ModularGroup.S • τ) : ℂ) := by
  rw [BelgianChocolate.MarkedRealAxis.cusp, cuspNomeDisc_coe, ModularGroup.coe_S_smul]
  congr 2
  simp only [div_eq_mul_inv]; ring

theorem markedCusp_mem_puncturedUnitDisc (τ : ℍ) : ‖BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ)‖ < 1 ∧
      BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ) ≠ 0 := by
  rw [markedCusp_eq_neg_nome]
  have h := (cuspNomeDisc (ModularGroup.S • τ)).property
  simpa only [norm_neg, neg_ne_zero] using h

/-- The filled cusp map recovers lambda in the marked coordinate. -/
theorem cuspU_markedCusp (τ : ℍ) : cuspU (BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ)) = lambdaRatio τ := by
  rw [markedCusp_eq_neg_nome, cuspU, neg_neg, cuspLambda_nome, lambdaRatio_S, sub_sub_cancel]

/-- The marked cusp coordinate is invariant under every integral period in the inverted chart. -/
theorem markedCusp_conjPeriod (n : ℤ) (τ : ℍ) : BelgianChocolate.MarkedRealAxis.cusp
      ((ModularGroup.S⁻¹ • (ModularGroup.T ^ (2 * n) • (ModularGroup.S • τ))) : ℍ) =
    BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ) := by
  rw [markedCusp_eq_neg_nome, markedCusp_eq_neg_nome, smul_inv_smul]
  have hNome : cuspNomeDisc (ModularGroup.T ^ (2 * n) • (ModularGroup.S • τ)) =
        cuspNomeDisc (ModularGroup.S • τ) :=
    (cuspNomeDisc_eq_iff _ _).mpr
      ⟨n, by simp only [UpperHalfPlane.modular_T_zpow_smul, Int.cast_mul, Int.cast_ofNat]⟩
  exact congrArg (fun q : PuncturedUnitDisc => -(q : ℂ)) hNome

end BelgianChocolate.ModularLambdaRatio

end ModularLambdaCuspMarked

/-! The punctured half-disc has a positive circle generator. A lift along that
circle is sufficient for the based lifting criterion on the whole punctured half-disc. -/

namespace BelgianChocolate.UpperHalfDisk

open Complex Metric Set Topology
open scoped Topology

/-- The open upper half of the unit disc. -/
def domain : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}

/-- We use the point `it` as the puncture. -/
def puncture (t : ℝ) : ℂ := (t : ℂ) * Complex.I

theorem domain_isOpen : IsOpen domain := by
  change IsOpen ({z : ℂ | ‖z‖ < 1} ∩ {z : ℂ | 0 < z.im})
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_im)

theorem puncture_mem {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : puncture t ∈ domain := by
  simp [domain, puncture, abs_of_pos ht, ht, ht1]

section Lifting

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A chosen fibre point extends to a lift when monodromy along a generating loop fixes it. -/
theorem existsUnique_lift_of_generatingLoop_monodromy {A : Type*} [TopologicalSpace A]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A] {a : A} (γ : Path a a)
    (hgen : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤)
    {p : E → X} (hp : IsCoveringMap p) (f : C(A, X)) {e : E} (he : p e = f a)
    (hfix : hp.monodromy (.mk (γ.map f.continuous)) ⟨e, he⟩ = ⟨e, he⟩) :
    ∃! F : C(A, E), F a = e ∧ p ∘ F = f := by
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let J := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range
  have hg : (FundamentalGroup.map f a) g ∈ J := by
    apply (hp.monodromy_eq_self_iff_mem_range ⟨e, he⟩ _).1
    simpa [g, Path.Homotopic.Quotient.mk_map] using hfix
  apply hp.existsUnique_continuousMap_lifts_of_range_le he
  rintro _ ⟨k, rfl⟩
  have hk : k ∈ Subgroup.zpowers g := by
    change k ∈ Subgroup.zpowers (FundamentalGroup.fromPath (.mk γ))
    rw [hgen]; exact Subgroup.mem_top _
  obtain ⟨n, rfl⟩ := hk
  rw [map_zpow]; exact J.zpow_mem hg n

end Lifting

open BelgianChocolate.ModularLambdaRatio

end BelgianChocolate.UpperHalfDisk

namespace BelgianChocolate.CuspSectorSign
open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-- Reflection turns the strict derivative estimate into an angularly uniform
estimate: the error is measured against `im z`, even near the real axis. -/
theorem eventually_im_error_le {f : ℂ → ℂ} {d ε : ℝ} (hd : HasStrictDerivAt f (d : ℂ) 0)
    (hreal : ∀ᶠ z in 𝓝 (0 : ℂ), f (conj z) = conj (f z)) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : ℂ), |(f z).im - d * z.im| ≤ ε * |z.im| := by
  have hb := (hasDerivAtFilter_iff_isLittleO.mp hd).def hε
  have ht : Tendsto (fun z : ℂ => (z, conj z)) (𝓝 0) (𝓝 (0,0)) := by
    simpa using (continuous_id.prodMk continuous_conj).continuousAt.tendsto (x := (0 : ℂ))
  filter_upwards [ht.eventually hb, hreal] with z hz hr
  simp only [smul_eq_mul] at hz
  rw [hr] at hz
  have he : f z - conj (f z) - (z - conj z) * (d : ℂ) = ((2 * ((f z).im - d * z.im) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp; ring
  have he' : z - conj z = ((2 * z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp; ring
  rw [he, he'] at hz
  simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hz
  linarith

open BelgianChocolate.ModularLambdaRatio

/-- The actual modular cusp function commutes with conjugation on its disk. -/
theorem cuspLambda_conj {q : ℂ} (hq : ‖q‖ < 1) : cuspLambda (conj q) = conj (cuspLambda q) := by
  by_cases hq0 : q = 0
  · simp [hq0, cuspLambda_zero]
  obtain ⟨τ, hτ⟩ := cuspNomeDisc_surjective ⟨q, hq, hq0⟩
  have he : (cuspNomeDisc τ : ℂ) = q := congrArg Subtype.val hτ
  have he' : (cuspNomeDisc (UpperHalfPlane.J • τ) : ℂ) = conj q := by
    rw [cuspNomeDisc_coe, ← he, cuspNomeDisc_coe, UpperHalfPlane.coe_J_smul, ← Complex.exp_conj]
    congr 1
    simp
  rw [← he', cuspLambda_nome, ← he, cuspLambda_nome]
  exact BelgianChocolate.ModularLambdaReflection.lambdaRatio_J τ

/-- Uniform angular estimate at the concrete modular cusp. -/
theorem cuspLambda_hasStrictDerivAt_zero : HasStrictDerivAt cuspLambda (16 : ℂ) 0 := by
  have ha : AnalyticAt ℂ cuspLambda 0 := by
    apply DifferentiableOn.analyticAt (s := ball (0 : ℂ) 1)
    · intro z hz
      exact (cuspLambda_differentiableAt (mem_ball_zero_iff.mp hz)).differentiableWithinAt
    · exact ball_mem_nhds 0 (by norm_num)
  exact ha.contDiffAt.hasStrictDerivAt cuspLambda_hasDerivAt_zero (show (⊤ : WithTop ℕ∞) ≠ 0 by simp)

theorem cuspLambda_im_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (0 : ℂ), |(cuspLambda q).im - 16 * q.im| ≤ ε * |q.im| := by
  apply eventually_im_error_le cuspLambda_hasStrictDerivAt_zero _ hε
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with q hq
  exact cuspLambda_conj (mem_ball_zero_iff.mp hq)

theorem cuspLambda_im_pos_near_zero : ∀ᶠ q in 𝓝 (0 : ℂ), 0 < q.im → 0 < (cuspLambda q).im := by
  filter_upwards [cuspLambda_im_error (by norm_num : (0 : ℝ) < 8)] with q hq him
  rw [abs_of_pos him] at hq
  have h := (abs_le.mp hq).1
  linarith

/-- The sector used by the candidate cusp is the entire high part of the
vertical strip `0 < re τ < 1`, with one height working for all directions. -/
theorem lambdaRatio_im_pos_at_cusp : ∀ᶠ τ : UpperHalfPlane in UpperHalfPlane.atImInfty,
      0 < τ.re → τ.re < 1 → 0 < (lambdaRatio τ).im := by
  have hq : Tendsto (fun τ : UpperHalfPlane => (cuspNomeDisc τ : ℂ)) UpperHalfPlane.atImInfty (𝓝 0) := by
    exact UpperHalfPlane.qParam_tendsto_atImInfty (h := 2) (by norm_num)
  filter_upwards [hq.eventually cuspLambda_im_pos_near_zero] with τ hτ h0 h1
  rw [← cuspLambda_nome τ]
  apply hτ
  rw [cuspNomeDisc_coe, Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  have he : ((Real.pi : ℂ) * I * (τ : ℂ)).im = Real.pi * τ.re := by simp
  rw [he]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

end BelgianChocolate.CuspSectorSign

/-! The marked cusp projection intertwines the modular and cusp coverings.
A one-cusp modular deck transformation becomes the identity on the cusp fibre. -/

namespace BelgianChocolate.ModularLambdaRatio

open Complex Set UpperHalfPlane
open scoped MatrixGroups

/-- The marked cusp projection valued in the punctured unit disc. -/
noncomputable def markedCuspDisc (τ : ℍ) : PuncturedUnitDisc :=
  ⟨BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ), markedCusp_mem_puncturedUnitDisc τ⟩

theorem markedCuspDisc_continuous : Continuous markedCuspDisc := by
  apply Continuous.subtype_mk
  have h : Continuous (fun τ : ℍ => ModularGroup.S • τ) :=
    continuous_const_smul ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S).toGL)
  have hn := (continuous_subtype_val.comp cuspNomeDisc_isQuotientMap.continuous).comp h
  exact hn.neg.congr fun τ => (markedCusp_eq_neg_nome τ).symm

theorem cuspUPunctured_markedCuspDisc (τ : ℍ) : cuspUPunctured (markedCuspDisc τ) = lambdaPunctured τ := by
  apply Subtype.ext
  rw [cuspUPunctured_coe]; exact cuspU_markedCusp τ

private theorem S_action_involutive (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  apply UpperHalfPlane.ext
  rw [ModularGroup.coe_S_smul, ModularGroup.coe_S_smul]
  field_simp [τ.ne_zero]

private theorem S_inv_smul_eq_S_smul (τ : ℍ) : ModularGroup.S⁻¹ • τ = ModularGroup.S • τ := by
  rw [← inv_smul_smul ModularGroup.S (ModularGroup.S • τ), S_action_involutive]

theorem markedCuspDisc_oneCuspDeck (τ : ℍ) : markedCuspDisc (oneCuspDeck • τ) = markedCuspDisc τ := by
  apply Subtype.ext
  change BelgianChocolate.MarkedRealAxis.cusp (↑(oneCuspDeck • τ) : ℂ) =
    BelgianChocolate.MarkedRealAxis.cusp (τ : ℂ)
  rw [oneCuspDeck_smul, mul_smul, mul_smul, S_inv_smul_eq_S_smul τ]
  have h := markedCusp_conjPeriod (1 : ℤ) τ
  rw [S_inv_smul_eq_S_smul] at h; simpa using h

/-- Projecting a modular monodromy endpoint through the marked cusp map gives
the corresponding endpoint for the cusp covering. -/
theorem cuspU_monodromy_projection {b c : ({0,1}ᶜ : Set ℂ)} (γ : Path b c) (e : lambdaPunctured ⁻¹' {b}) :
    (cuspUPunctured_isCoveringMap.monodromy (.mk γ)
      ⟨markedCuspDisc e, (cuspUPunctured_markedCuspDisc e).trans e.2⟩ : PuncturedUnitDisc) =
      markedCuspDisc (lambdaPunctured_isCoveringMap.monodromy (.mk γ) e) := by
  let P := lambdaPunctured_isCoveringMap
  let Q := cuspUPunctured_isCoveringMap
  have he : γ 0 = lambdaPunctured (e : ℍ) := γ.source.trans e.2.symm
  let Γ := P.liftPath γ e he
  let m : C(ℍ, PuncturedUnitDisc) := ⟨markedCuspDisc, markedCuspDisc_continuous⟩
  have hΓ := P.liftPath_lifts γ e he
  have hΓ' : cuspUPunctured ∘ (m.comp Γ : unitInterval → PuncturedUnitDisc) = γ := by
    funext s
    change cuspUPunctured (markedCuspDisc (Γ s)) = γ s
    rw [cuspUPunctured_markedCuspDisc]; exact congrFun hΓ s
  have h0 : (m.comp Γ) 0 = markedCuspDisc e := by
    change markedCuspDisc (Γ 0) = _
    rw [P.liftPath_zero]
  rw [Q.monodromy_eq_apply_one hΓ' h0, P.monodromy_eq_apply_one hΓ (P.liftPath_zero ..)]; rfl

/-- If the positive one-cusp deck step is the actual modular monodromy, the projected cusp lift is closed. -/
theorem cuspU_monodromy_eq_self_of_oneCuspDeck {b : ({0,1}ᶜ : Set ℂ)}
    (γ : Path b b) (e : lambdaPunctured ⁻¹' {b})
    (h : (lambdaPunctured_isCoveringMap.monodromy (.mk γ) e : ℍ) = oneCuspDeck • (e : ℍ)) :
    cuspUPunctured_isCoveringMap.monodromy (.mk γ)
      ⟨markedCuspDisc e, (cuspUPunctured_markedCuspDisc e).trans e.2⟩ =
      ⟨markedCuspDisc e, (cuspUPunctured_markedCuspDisc e).trans e.2⟩ := by
  apply Subtype.ext
  rw [cuspU_monodromy_projection, h, markedCuspDisc_oneCuspDeck]

end BelgianChocolate.ModularLambdaRatio
