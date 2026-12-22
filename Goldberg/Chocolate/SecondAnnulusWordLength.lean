import Goldberg.Chocolate.SourceDiskCompetitor
import Goldberg.Chocolate.FirstAnnulusEmbedding
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Goldberg.Chocolate.FirstAnnulusStrip
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Goldberg.Shared.ModularLambdaCuspLabels

namespace BelgianChocolate.SecondAnnulusTopology
open Complex Metric Set unitInterval BelgianChocolate.SourceDiskPaths
open BelgianChocolate.FirstAnnulus (positiveCircleLoop halfTurn)
open BelgianChocolate.FirstAnnulusHomotopySupport

/-- The positive reference circle meets the two outermost marked peripheral
circles at their own outer real intercepts. -/
noncomputable def referenceCircle {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) : C(Circle, scaledDisk t) where
  toFun ζ := ⟨(6/5:ℂ)*(ζ:ℂ), by
    have h : ‖(6/5:ℂ)*(ζ:ℂ)‖ = 6/5 := by rw [norm_mul, Circle.norm_coe]; norm_num
    have hR : 10 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
    refine ⟨by rw [h]; linarith, ?_, ?_, ?_⟩ <;> intro he <;> rw [he] at h <;> norm_num at h⟩
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

noncomputable def referenceLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :=
  positiveCircleLoop.map (referenceCircle ht ht').continuous

theorem referenceLoop_formula {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (s : unitInterval) :
    (((referenceLoop ht ht') s : scaledDisk t):ℂ) =
      (6/5:ℂ)*Complex.exp ((((2*Real.pi)*(s:ℝ):ℝ):ℂ)*Complex.I) := rfl

theorem referenceLoop_im {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (s : unitInterval) :
    (((referenceLoop ht ht') s : scaledDisk t):ℂ).im = (6/5)*Real.sin (2*Real.pi*(s:ℝ)) := by
  have he (u : ℝ) : (Complex.exp ((u:ℂ)*Complex.I)).im = Real.sin u := by
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [referenceLoop_formula]
  generalize 2*Real.pi*(s:ℝ) = θ
  simp only [Complex.mul_im]; norm_num [he]

theorem referenceLoop_gate_values {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    (((referenceLoop ht ht') 0 : scaledDisk t):ℂ) = 6/5 ∧
    (((referenceLoop ht ht') halfTurn : scaledDisk t):ℂ) = -6/5 ∧
    (((referenceLoop ht ht') 1 : scaledDisk t):ℂ) = 6/5 := by
  have hz : (((referenceLoop ht ht') 0 : scaledDisk t):ℂ) = 6/5 := by
    rw [referenceLoop_formula]; norm_num
  refine ⟨hz, ?_, ?_⟩
  · rw [referenceLoop_formula]
    change (6/5:ℂ)*Complex.exp ((((2*Real.pi)*(1/2):ℝ):ℂ)*Complex.I) = -6/5
    rw [show (2*Real.pi)*(1/2:ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
    ring
  · rw [show (referenceLoop ht ht') 1 = (referenceLoop ht ht') 0 from
      (referenceLoop ht ht').target.trans (referenceLoop ht ht').source.symm]
    exact hz

theorem referenceLoop_halves {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    let γ := referenceLoop ht ht'
    ((γ.subpath 0 halfTurn).trans (γ.subpath halfTurn 1)).Homotopic (γ.cast γ.source γ.target) := by
  dsimp only
  rw [← Path.subpath_zero_one]; exact Path.Homotopic.subpath_trans_subpath _ _ _ _

theorem referenceLoop_upper_im {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {s : unitInterval} (hs : (s:ℝ) ∈ Ioo 0 1) :
    0 < ((((referenceLoop ht ht').subpath 0 halfTurn s : scaledDisk t):ℂ)).im := by
  change 0 < (((referenceLoop ht ht') (Icc.convexComb 0 halfTurn s) : scaledDisk t):ℂ).im
  rw [referenceLoop_im, Icc.coe_convexComb]
  apply mul_pos (by norm_num)
  apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [halfTurn] <;>
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hs.1, mul_pos Real.pi_pos (sub_pos.mpr hs.2)]

theorem referenceLoop_lower_im {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {s : unitInterval} (hs : (s:ℝ) ∈ Ioo 0 1) :
    ((((referenceLoop ht ht').subpath halfTurn 1 s : scaledDisk t):ℂ)).im < 0 := by
  change (((referenceLoop ht ht') (Icc.convexComb halfTurn 1 s) : scaledDisk t):ℂ).im < 0
  rw [referenceLoop_im, Icc.coe_convexComb]
  apply mul_neg_of_pos_of_neg (by norm_num)
  let θ := 2*Real.pi*((1-(s:ℝ))*(1/2)+(s:ℝ)*1)
  change Real.sin θ < 0
  rw [← Real.sin_sub_two_pi]
  apply Real.sin_neg_of_neg_of_neg_pi_lt <;> dsimp [θ] <;>
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hs.1, mul_pos Real.pi_pos (sub_pos.mpr hs.2)]

theorem disk_of_strict_im {t : ℝ} {z : ℂ} (hz : z ∈ ball 0 (1/t)) (hi : z.im ≠ 0) : z ∈ scaledDisk t := by
  refine ⟨mem_ball_zero_iff.mp hz, ?_, ?_, ?_⟩ <;> intro he <;> exact hi (by simp [he])

private theorem param_mem {u : unitInterval} (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) : (u:ℝ) ∈ Ioo 0 1 :=
  ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu₀ (Subtype.ext h.symm)), lt_of_le_of_ne u.2.2 (fun h ↦ hu₁ (Subtype.ext h))⟩

/-- Weak upper and lower paths between the two real gates have the homotopy
class of the actual reference circle when traversed in that order. -/
theorem reference_class_of_weak_half_paths {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (p : Path (referenceLoop ht ht' 0) (referenceLoop ht ht' halfTurn))
    (q : Path (referenceLoop ht ht' halfTurn) (referenceLoop ht ht' 1))
    (hup : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → 0 ≤ (p u : ℂ).im)
    (hlo : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → (q u : ℂ).im ≤ 0) :
    (p.trans q).Homotopic ((referenceLoop ht ht').cast (referenceLoop ht ht').source
      (referenceLoop ht ht').target) := by
  let γ := referenceLoop ht ht'
  have hs : scaledDisk t ⊆ ball (0:ℂ) (1/t) := fun _ hx ↦ mem_ball_zero_iff.mpr hx.1
  have hp : p.Homotopic (γ.subpath 0 halfTurn) := by
    apply homotopic_of_weak_strict_linear_side (convex_ball (0:ℂ) (1/t)) hs imCLM.toLinearMap
    · intro z hz hi
      exact disk_of_strict_im hz (ne_of_gt hi)
    · exact hup
    · intro u hu₀ hu₁
      exact referenceLoop_upper_im ht ht' (param_mem hu₀ hu₁)
  have hq : q.Homotopic (γ.subpath halfTurn 1) := by
    apply homotopic_of_weak_strict_linear_side (convex_ball (0:ℂ) (1/t)) hs (-imCLM.toLinearMap)
    · intro z hz hi
      exact disk_of_strict_im hz (ne_of_lt (neg_pos.mp hi))
    · intro u hu₀ hu₁
      exact neg_nonneg.mpr (hlo u hu₀ hu₁)
    · intro u hu₀ hu₁
      exact neg_pos.mpr (referenceLoop_lower_im ht ht' (param_mem hu₀ hu₁))
  exact (hp.hcomp hq).trans (referenceLoop_halves ht ht')

end BelgianChocolate.SecondAnnulusTopology

/-! The second Joukowski annulus and the actual center circle of its logarithmic strip. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set Metric Topology BelgianChocolate.FirstAnnulus

/-- The same map in the normalized coordinate `s = i z / t`. -/
noncomputable def normalizedEmbedding (w : ℂ) : ℂ := -joukowski 1 w

theorem normalizedEmbedding_differentiableOn : DifferentiableOn ℂ normalizedEmbedding (radialAnnulus 19) :=
  fun _ hw => (joukowski_differentiableAt (κ := 1) hw.1).neg.differentiableWithinAt

/-- Exact limiting major semiaxis of the outer ellipse in normalized coordinates. -/
theorem normalizedEmbedding_norm_lt {w : ℂ} (hw : w ∈ radialAnnulus 19) :
    ‖normalizedEmbedding w‖ < 181/19 := by
  obtain ⟨hr,hR⟩ := hw
  let r := ‖w‖
  have hpos : 0 < r := zero_lt_one.trans hr
  have hrad : r + r⁻¹ < 19 + (19:ℝ)⁻¹ := by
    have hp : 0 < (19-r)*(19*r-1) := mul_pos (by linarith) (by linarith)
    field_simp; nlinarith
  calc
    ‖normalizedEmbedding w‖ = (1/2:ℝ)*‖w+w⁻¹‖ := by simp [normalizedEmbedding,joukowski]
    _ ≤ (1/2:ℝ)*(r+r⁻¹) := by
      gcongr
      simpa [r] using norm_add_le w w⁻¹
    _ < 181/19 := by linarith

/-- The whole image avoids the real segment containing all three marked points. -/
theorem normalizedEmbedding_avoids_slit {w : ℂ} (hw : 1 < ‖w‖) : normalizedEmbedding w ∉ slit 1 := by
  intro h
  apply joukowski_notMem_slit (κ := 1) (by norm_num) hw
  rcases h with ⟨him,hre⟩
  exact ⟨by simpa [normalizedEmbedding] using him, by simpa [normalizedEmbedding] using hre⟩

open BelgianChocolate.SourceDiskPaths

/-- The normalized image avoids all three source punctures as well as the unit-disk boundary. -/
theorem normalizedEmbedding_mapsTo {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    MapsTo normalizedEmbedding (radialAnnulus 19) (scaledDisk t) := by
  intro w hw
  have hR : 10 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  have h := normalizedEmbedding_avoids_slit hw.1
  have hne (a : ℂ) (ha : a ∈ slit 1) : normalizedEmbedding w ≠ a := fun he => h (he ▸ ha)
  refine ⟨by linarith [normalizedEmbedding_norm_lt hw], hne 0 ?_, hne (-1) ?_, hne 1 ?_⟩ <;>
    norm_num [slit]

/-- A genuine parameterization of the middle circle before applying Joukowski. -/
noncomputable def centerParameter (ζ : Circle) : ℂ := (Real.sqrt 19:ℂ)*(ζ:ℂ)

private theorem sqrt19_bounds : 4 < Real.sqrt 19 ∧ Real.sqrt 19 < 5 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

theorem centerParameter_mem (ζ : Circle) : centerParameter ζ ∈ radialAnnulus 19 := by
  change 1 < ‖_‖ ∧ ‖_‖ < 19
  simp only [centerParameter,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor <;> linarith [sqrt19_bounds.1,sqrt19_bounds.2]

/-- The normalized center ellipse in the complete three-puncture source disk. -/
noncomputable def stripCenterCircle {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) : C(Circle, scaledDisk t) where
  toFun ζ := ⟨normalizedEmbedding (centerParameter ζ), normalizedEmbedding_mapsTo ht ht' (centerParameter_mem _)⟩
  continuous_toFun := Continuous.subtype_mk (normalizedEmbedding_differentiableOn.continuousOn.comp_continuous
      (show Continuous centerParameter by unfold centerParameter; fun_prop) centerParameter_mem) _

theorem exp_logCenterSegment_zero (u : unitInterval) :
    Complex.exp (logCenterSegment (Real.log 19) 0 u) = centerParameter (positiveCircleLoop u) := by
  change Complex.exp ⟨Real.log 19/2,0+2*Real.pi*(u:ℝ)⟩ =
    (Real.sqrt 19 : ℂ) * Complex.exp (((2*Real.pi*(u:ℝ):ℝ):ℂ)*Complex.I)
  rw [zero_add, Complex.mk_eq_add_mul_I, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half,
    Real.exp_log (by norm_num : (0:ℝ)<19)]

/-- The path used by the strip estimate is the actual positive annulus center in the source. -/
theorem stripCenterCircle_positiveLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (u : unitInterval) :
    ((positiveCircleLoop.map (stripCenterCircle ht ht').continuous u : scaledDisk t):ℂ) =
      normalizedEmbedding (Complex.exp (logCenterSegment (Real.log 19) 0 u)) := by
  rw [exp_logCenterSegment_zero]; rfl

end BelgianChocolate.SecondAnnulus

/-! The strip lifting and trace step for a loop with a specified actual
modular monodromy. The basepoint of the loop is the true strip center. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups Manifold
open BelgianChocolate.FirstAnnulus BelgianChocolate.ModularLambdaRatio

private theorem cast_monodromy_coe {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {P : E → X} (hp : IsCoveringMap P) {p : E} {a : X} (e : P p = a) (γ : Path a a) :
    (hp.monodromy (.mk (γ.cast e e)) ⟨p,rfl⟩ : E) = (hp.monodromy (.mk γ) ⟨p,e⟩ : E) := by
  subst a
  rfl

/-- Derive the trace inequality by lifting the annulus map to the actual
upper half-plane covering of the twice-punctured plane. -/
theorem trace_le_of_lambda_center_label {R : ℝ} (hR : 1 < R) (y : ℝ)
    {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b (radialAnnulus R))
    (hbX : MapsTo b (radialAnnulus R) ({0,1}ᶜ : Set ℂ)) {a : ({0,1}ᶜ : Set ℂ)} (γ : Path a a)
    (hγ : ∀ u : unitInterval, b (Complex.exp (logCenterSegment (Real.log R) y u)) = (γ u : ℂ))
    (e : lambdaPunctured ⁻¹' {a}) (g : SL(2,ℤ)) (hg : sl2zToPSL2R g • (e : ℍ) =
      (lambdaPunctured_isCoveringMap.monodromy (.mk γ) e : ℍ)) :
    2*Real.arcosh (|(((g : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ):ℝ)|/2) ≤ 2*Real.pi^2/Real.log R := by
  let X : Set ℂ := {0,1}ᶜ
  let Q : ℂ → ℂ := lambdaRatio ∘ ofComplex
  have hX : IsOpen X := isOpen_compl_iff.mpr ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed
  have hQ (z : ℍ) : Q z = (lambdaPunctured z : ℂ) := by simp [Q,lambdaPunctured]
  have hPmem (z : ℍ) : Q z ∈ X := hQ z ▸ (lambdaPunctured z).2
  have hsub : (fun z : ℍ ↦ (⟨Q z,hPmem z⟩ : X)) = lambdaPunctured := funext fun z ↦ Subtype.ext (hQ z)
  have hcov : IsCoveringMapOn (fun z : ℍ ↦ Q z) X :=
    IsCoveringMapOn.of_isCoveringMap_subtype hX hPmem (hsub ▸ lambdaPunctured_isCoveringMap)
  have hdiff : DifferentiableOn ℂ Q upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  have hder (z : ℍ) : DifferentiableAt ℂ Q z ∧ deriv Q z ≠ 0 :=
    ⟨hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos), lambdaRatio_deriv_ne_zero z⟩
  have hL := Real.log_pos hR
  let S := logStrip (Real.log R)
  let z₀ : S := ⟨⟨Real.log R/2,y⟩, by
    change 0 < Real.log R/2 ∧ Real.log R/2 < Real.log R
    constructor <;> linarith⟩
  have hseg (u : unitInterval) : logCenterSegment (Real.log R) y u ∈ S := by
    change 0 < Real.log R/2 ∧ Real.log R/2 < Real.log R
    constructor <;> linarith
  let p : ℍ := e
  have he : lambdaPunctured p = a := e.2
  have hb₀ : Q p = b (Complex.exp z₀) := by
    have hz : logCenterSegment (Real.log R) y 0 = (z₀ : ℂ) := by simp [z₀,logCenterSegment]
    rw [← hz, hγ, γ.source, hQ, he]
  obtain ⟨F,hF,hFm,hF₀,hFQ⟩ := exists_strip_holomorphicLift hR hcov hder hb hbX z₀ p hb₀
  let A := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g
  have htrace : 2 * Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) ≤
      2 * Real.pi ^ 2 / Real.log R := by
    let γ' := γ.cast he he
    apply logStrip_trace_length_le_of_monodromy hR y hF hFm lambdaPunctured_isCoveringMap p hF₀.symm γ' _ A
    · calc
        A • p = sl2zToPSL2R g • p := by rw [sl2zToPSL2R_apply, UpperHalfPlane.pslMk_smul]
        _ = (lambdaPunctured_isCoveringMap.monodromy (.mk γ) e : ℍ) := hg
        _ = (lambdaPunctured_isCoveringMap.monodromy (.mk γ') ⟨p,rfl⟩ : ℍ) :=
          (cast_monodromy_coe lambdaPunctured_isCoveringMap he γ).symm
    · intro u
      apply Subtype.ext
      change (lambdaPunctured (liftCenterSegment hL y hF.continuousOn hFm u) : ℂ) = (γ u : ℂ)
      rw [← hQ]; exact (hFQ _ (hseg u)).trans (hγ u)
  simpa [A, Matrix.trace_fin_two] using htrace

end BelgianChocolate.SecondAnnulus

/-! The trace bound on the actual second Joukowski center for a normalized competitor. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups
open BelgianChocolate.FirstAnnulus (positiveCircleLoop logCenterSegment)
open BelgianChocolate.SourceDiskPaths (scaledDisk)
open BelgianChocolate.ModularLambdaRatio

/-- A holomorphic source competitor viewed as a map into the two-puncture target. -/
noncomputable def scaledCompetitor {t : ℝ} (φ : ℂ → ℂ) (hd : DifferentiableOn ℂ φ (scaledDisk t))
    (hm : MapsTo φ (scaledDisk t) ({0,1}ᶜ : Set ℂ)) :
    C(scaledDisk t, ({0,1}ᶜ : Set ℂ)) where
  toFun z := ⟨φ z, hm z.property⟩
  continuous_toFun := hd.continuousOn.domRestrict.subtype_mk _

/-- Image of the genuine positive center under a normalized competitor. -/
noncomputable def imageCenterLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (f : C(scaledDisk t, ({0,1}ᶜ : Set ℂ))) :
    Path (f (stripCenterCircle ht ht' 1)) (f (stripCenterCircle ht ht' 1)) :=
  (positiveCircleLoop.map (stripCenterCircle ht ht').continuous).map f.continuous

theorem imageCenterLoop_apply {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (φ : ℂ → ℂ) (hd : DifferentiableOn ℂ φ (scaledDisk t))
    (hm : MapsTo φ (scaledDisk t) ({0,1}ᶜ : Set ℂ)) (u : unitInterval) :
    ((imageCenterLoop ht ht' (scaledCompetitor φ hd hm) u) : ℂ) =
      φ (normalizedEmbedding (Complex.exp (logCenterSegment (Real.log 19) 0 u))) :=
  congrArg φ (stripCenterCircle_positiveLoop ht ht' u)

/-- A matrix representing the actual lambda monodromy of this center obeys the radius-19
length bound and the strict integral trace bound. -/
theorem r19_trace_bound_of_center_monodromy {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (scaledDisk t)) (hm : MapsTo φ (scaledDisk t) ({0,1}ᶜ : Set ℂ))
    (e : lambdaPunctured ⁻¹' {scaledCompetitor φ hd hm (stripCenterCircle ht ht' 1)}) (g : SL(2,ℤ))
    (hg : sl2zToPSL2R g • (e : UpperHalfPlane) = (lambdaPunctured_isCoveringMap.monodromy
        (.mk (imageCenterLoop ht ht' (scaledCompetitor φ hd hm))) e : UpperHalfPlane)) :
    2 * Real.arcosh (|(((g : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ):ℝ)|/2) ≤ 2 * Real.pi^2/Real.log 19 ∧
      |(g : Matrix (Fin 2) (Fin 2) ℤ).trace| < 38 := by
  have h := trace_le_of_lambda_center_label (by norm_num : (1:ℝ) < 19) 0
    (hd.comp normalizedEmbedding_differentiableOn (normalizedEmbedding_mapsTo ht ht'))
    (hm.comp (normalizedEmbedding_mapsTo ht ht')) (imageCenterLoop ht ht' (scaledCompetitor φ hd hm))
    (fun u => (imageCenterLoop_apply ht ht' φ hd hm u).symm) e g hg
  refine ⟨h,?_⟩
  exact_mod_cast BelgianChocolate.AnnulusLengthArithmetic.abs_trace_lt_thirty_eight h

/-- The manuscript's odd reflection exponent must be one when its three-letter element
represents the observed center monodromy. -/
theorem r19_one_of_actual_center_monodromy {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (scaledDisk t)) (hm : MapsTo φ (scaledDisk t) ({0,1}ᶜ : Set ℂ))
    (e : lambdaPunctured ⁻¹' {scaledCompetitor φ hd hm (stripCenterCircle ht ht' 1)}) {n : ℤ} (hn : Odd n)
    (hg : sl2zToPSL2R (tripleMatrix n) • (e : UpperHalfPlane) = (lambdaPunctured_isCoveringMap.monodromy
        (.mk (imageCenterLoop ht ht' (scaledCompetitor φ hd hm))) e : UpperHalfPlane)) :
    n = 1 :=
  one_of_odd_and_length_bound hn (r19_trace_bound_of_center_monodromy ht ht' hd hm e _ hg).1

end BelgianChocolate.SecondAnnulus

/-! Deform the actual center ellipse to the positive reference circle within the three-puncture disk. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set Metric BelgianChocolate.SourceDiskPaths
open BelgianChocolate.FirstAnnulus (positiveCircleLoop normalizedCore)
open BelgianChocolate.SecondAnnulusTopology (referenceCircle referenceLoop)

private noncomputable def rotatedDirection (s : unitInterval) (ζ : Circle) : ℂ :=
  Complex.exp (((((1-(s:ℝ))*Real.pi : ℝ) : ℂ))*Complex.I) * (ζ:ℂ)

private theorem continuous_rotatedDirection :
    Continuous (fun v : unitInterval × Circle => rotatedDirection v.1 v.2) := by
  unfold rotatedDirection; fun_prop

private theorem norm_rotatedDirection (s : unitInterval) (ζ : Circle) : ‖rotatedDirection s ζ‖ = 1 := by
  simp [rotatedDirection,Complex.norm_exp,Complex.mul_re]

private theorem rotatedDirection_zero (ζ : Circle) : rotatedDirection 0 ζ = -(ζ:ℂ) := by
  simp [rotatedDirection]

private theorem rotatedDirection_one (ζ : Circle) : rotatedDirection 1 ζ = (ζ:ℂ) := by simp [rotatedDirection]

/-- Coefficients of the unit direction and its inverse in the intermediate ellipses. -/
private noncomputable def firstCoeff (s : unitInterval) : ℝ := (1-(s:ℝ))*(Real.sqrt 19/2) + (s:ℝ)*(6/5)
private noncomputable def secondCoeff (s : unitInterval) : ℝ := (1-(s:ℝ))*((Real.sqrt 19)⁻¹/2)

private theorem coeff_bounds (s : unitInterval) : 0 ≤ firstCoeff s ∧ 0 ≤ secondCoeff s ∧
    1 < firstCoeff s - secondCoeff s ∧ firstCoeff s + secondCoeff s < 10 := by
  have hr₀ : 4 < Real.sqrt 19 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr₁ : Real.sqrt 19 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hi₀ : 0 < (Real.sqrt 19)⁻¹ := by positivity
  have hi₁ : (Real.sqrt 19)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hs := s.property.1
  have hs' := sub_nonneg.mpr s.property.2
  refine ⟨?_,?_,?_,?_⟩
  · unfold firstCoeff
    positivity
  · unfold secondCoeff
    positivity
  · have h := (convex_Ioi (1:ℝ)) (show (Real.sqrt 19 - (Real.sqrt 19)⁻¹)/2 ∈ Ioi 1 by
        rw [Set.mem_Ioi]; linarith) (show (6/5:ℝ) ∈ Ioi 1 by norm_num) hs' hs (by ring)
    change 1 < (1-(s:ℝ))*((Real.sqrt 19 - (Real.sqrt 19)⁻¹)/2) + (s:ℝ)*(6/5) at h
    unfold firstCoeff secondCoeff; linarith
  · have h := (convex_Iio (10:ℝ)) (show (Real.sqrt 19 + (Real.sqrt 19)⁻¹)/2 ∈ Iio 10 by
        rw [Set.mem_Iio]; linarith) (show (6/5:ℝ) ∈ Iio 10 by norm_num) hs' hs (by ring)
    change (1-(s:ℝ))*((Real.sqrt 19 + (Real.sqrt 19)⁻¹)/2) + (s:ℝ)*(6/5) < 10 at h
    unfold firstCoeff secondCoeff; linarith

private noncomputable def ellipseBlend (s : unitInterval) (ζ : Circle) : ℂ :=
  (firstCoeff s:ℂ) * rotatedDirection s ζ + (secondCoeff s:ℂ) * (rotatedDirection s ζ)⁻¹

private theorem ellipseBlend_mem {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (s : unitInterval) (ζ : Circle) : ellipseBlend s ζ ∈ scaledDisk t := by
  obtain ⟨hc,hd,hdiff,hsum⟩ := coeff_bounds s
  have h₁ : ‖(firstCoeff s:ℂ) * rotatedDirection s ζ‖ = firstCoeff s := by
    simp [norm_rotatedDirection,abs_of_nonneg hc]
  have h₂ : ‖(secondCoeff s:ℂ) * (rotatedDirection s ζ)⁻¹‖ = secondCoeff s := by
    simp [norm_rotatedDirection,abs_of_nonneg hd]
  have hu := norm_add_le ((firstCoeff s:ℂ) * rotatedDirection s ζ)
    ((secondCoeff s:ℂ) * (rotatedDirection s ζ)⁻¹)
  rw [← ellipseBlend,h₁,h₂] at hu
  have hl := norm_sub_le (ellipseBlend s ζ) ((secondCoeff s:ℂ) * (rotatedDirection s ζ)⁻¹)
  rw [show ellipseBlend s ζ - (secondCoeff s:ℂ) * (rotatedDirection s ζ)⁻¹ =
      (firstCoeff s:ℂ) * rotatedDirection s ζ from add_sub_cancel_right _ _,h₁,h₂] at hl
  have hlow : 1 < ‖ellipseBlend s ζ‖ := by linarith
  have hrad : 10 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  refine ⟨by linarith,?_,?_,?_⟩ <;> intro he <;> rw [he] at hlow <;> norm_num at hlow

private theorem ellipseBlend_continuous :
    Continuous (fun v : unitInterval × Circle => ellipseBlend v.1 v.2) := by
  have hc : Continuous (fun v : unitInterval × Circle => (firstCoeff v.1:ℂ)) := by unfold firstCoeff; fun_prop
  have hd : Continuous (fun v : unitInterval × Circle => (secondCoeff v.1:ℂ)) := by
    unfold secondCoeff; fun_prop
  have hne (v : unitInterval × Circle) : rotatedDirection v.1 v.2 ≠ 0 := by
    intro he
    have h := norm_rotatedDirection v.1 v.2
    simp [he] at h
  exact (hc.mul continuous_rotatedDirection).add (hd.mul (continuous_rotatedDirection.inv₀ hne))

private theorem ellipseBlend_zero (ζ : Circle) :
    ellipseBlend 0 ζ = normalizedEmbedding (centerParameter ζ) := by
  simp [ellipseBlend,rotatedDirection_zero,firstCoeff,secondCoeff,normalizedEmbedding,
    FirstAnnulus.joukowski,centerParameter,mul_inv_rev]
  ring

private theorem ellipseBlend_one (ζ : Circle) : ellipseBlend 1 ζ = (6/5:ℂ)*(ζ:ℂ) := by
  simp [ellipseBlend,rotatedDirection_one,firstCoeff,secondCoeff]

/-- Rotate away the sign from `s=i z/t`, keeping positive orientation, and deform the center
ellipse to the circle of radius `6/5`. All intermediate loops avoid all three punctures. -/
noncomputable def stripCenterToReference {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    (stripCenterCircle ht ht').Homotopy (referenceCircle ht ht') where
  toFun v := ⟨ellipseBlend v.1 v.2,ellipseBlend_mem ht ht' v.1 v.2⟩
  continuous_toFun := ellipseBlend_continuous.subtype_mk _
  map_zero_left ζ := Subtype.ext (ellipseBlend_zero ζ)
  map_one_left ζ := Subtype.ext (ellipseBlend_one ζ)

/-- Based transport of the true center around the reference circle, with its tail recorded. -/
theorem reference_tailed_stripCenter {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    let γ := positiveCircleLoop.map (stripCenterCircle ht ht').continuous
    ∃ q : Path (referenceCircle ht ht' 1) (stripCenterCircle ht ht' 1),
      ((q.trans γ).trans q.symm).Homotopic (referenceLoop ht ht') := by
  let H := (stripCenterToReference ht ht').symm
  exact ⟨H.evalAt 1, FirstAnnulusTransport.free_homotopy_tailed_homotopy H positiveCircleLoop⟩

/-- Pull any based word identification for the positive reference circle back to the
actual strip center. The two explicitly oriented tails are composed in traversal order. -/
theorem stripCenter_word_of_reference_word {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {b : scaledDisk t} (word : Path b b) (hword : ∃ r : Path b (referenceCircle ht ht' 1),
      ((r.trans (referenceLoop ht ht')).trans r.symm).Homotopic word) :
    ∃ q : Path b (stripCenterCircle ht ht' 1),
      ((q.trans (positiveCircleLoop.map (stripCenterCircle ht ht').continuous)).trans q.symm).Homotopic word := by
  obtain ⟨r,hr⟩ := hword
  obtain ⟨q,hq⟩ := reference_tailed_stripCenter ht ht'
  refine ⟨r.trans q, ?_⟩
  apply Path.Homotopic.Quotient.eq.mp
  rw [← Path.Homotopic.Quotient.eq.mpr hr]
  have h := Path.Homotopic.Quotient.eq.mpr hq
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at h ⊢
  rw [← h]; simp only [Path.Homotopic.Quotient.trans_assoc]

end BelgianChocolate.SecondAnnulus

/-! The positive three-peripheral word in the full scaled disk. -/
namespace BelgianChocolate.SecondAnnulusTopology
open Complex Metric Set unitInterval BelgianChocolate.SourceDiskPaths
open BelgianChocolate.FirstAnnulusHomotopySupport

private noncomputable def gapValue (k u : ℝ) : ℂ := ⟨4/5 - (3/5)*u, -k*u*(1-u)⟩

private theorem gap_mem {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (k u : I) : gapValue k u ∈ scaledDisk t := by
  have hx : 0 < (gapValue k u).re ∧ (gapValue k u).re < 1 := by
    change 0 < 4/5 - 3/5*(u:ℝ) ∧ 4/5 - 3/5*(u:ℝ) < 1
    constructor <;> linarith [u.property.1,u.property.2]
  have hm : 0 ≤ (k:ℝ)*(u:ℝ)*(1-(u:ℝ)) := by
    exact mul_nonneg (mul_nonneg k.property.1 u.property.1) (sub_nonneg.mpr u.property.2)
  have hm' : (k:ℝ)*(u:ℝ)*(1-(u:ℝ)) ≤ 1 :=
    calc
      _ ≤ (1:ℝ)*1*(1-(u:ℝ)) := by
        gcongr <;> first | exact k.property.2 | exact u.property.2 | exact u.property.1 | exact sub_nonneg.mpr u.property.2
      _ ≤ 1 := by linarith [u.property.1]
  have hi : |(gapValue k u).im| ≤ 1 := by
    change |-(k:ℝ)*(u:ℝ)*(1-(u:ℝ))| ≤ 1
    rw [neg_mul, neg_mul, abs_neg, abs_of_nonneg hm]; exact hm'
  have hR : 10 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb := Complex.norm_le_abs_re_add_abs_im (gapValue k u)
    rw [abs_of_pos hx.1] at hb; linarith
  all_goals intro he; rw [he] at hx; norm_num at hx

private noncomputable def gapPath {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {a b : scaledDisk t} (ha : (a:ℂ)=4/5) (hb : (b:ℂ)=1/5) (k : I) : Path a b where
  toFun u := ⟨gapValue k u, gap_mem ht ht' k u⟩
  continuous_toFun := Continuous.subtype_mk (by
    have he (u : I) : gapValue k u = ((4/5-(3/5)*(u:ℝ):ℝ):ℂ) + ((-(k:ℝ)*(u:ℝ)*(1-(u:ℝ)):ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [gapValue]
    simp_rw [he]
    fun_prop) _
  source' := by
    apply Subtype.ext
    change gapValue (k:ℝ) 0 = (a:ℂ)
    rw [ha]
    apply Complex.ext <;> norm_num [gapValue,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  target' := by
    apply Subtype.ext
    change gapValue (k:ℝ) 1 = (b:ℂ)
    rw [hb]
    apply Complex.ext <;> norm_num [gapValue,Complex.div_re,Complex.div_im,Complex.normSq_apply]

/-- Any weakly lower path between the adjacent inner gates is homotopic
relative its endpoints to a real path lying in the gap between zero and one. -/
theorem lower_gap_homotopic_real {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {a b : scaledDisk t} (ha : (a:ℂ)=4/5) (hb : (b:ℂ)=1/5) (p : Path a b) (hp : ∀ u, (p u:ℂ).im ≤ 0) :
    ∃ q : Path a b, (∀ u, (q u:ℂ).im = 0) ∧ p.Homotopic q := by
  let q := gapPath ht ht' ha hb 0
  let v := gapPath ht ht' ha hb 1
  have hq : ∀ u, (q u:ℂ).im = 0 := by intro u; change -(0:ℝ)*(u:ℝ)*(1-(u:ℝ))=0; ring
  have hv : ∀ u : I, u ≠ 0 → u ≠ 1 → (v u:ℂ).im < 0 := by
    intro u h0 h1
    have hu₀ : 0 < (u:ℝ) := lt_of_le_of_ne u.2.1 (fun he ↦ h0 (Subtype.ext he.symm))
    have hu₁ : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun he ↦ h1 (Subtype.ext he))
    change -(1:ℝ)*(u:ℝ)*(1-(u:ℝ)) < 0; nlinarith [mul_pos hu₀ (sub_pos.mpr hu₁)]
  have hweak (c : Path a b) (hc : ∀ u, (c u:ℂ).im ≤ 0) : c.Homotopic v := by
    apply homotopic_of_weak_strict_linear_side (Ω:=scaledDisk t) (convex_ball (0:ℂ) (1/t))
      (fun _ h ↦ mem_ball_zero_iff.mpr h.1) (-imCLM.toLinearMap)
    · intro z hz h; exact mem_scaledDisk_of_im_ne_zero (mem_ball_zero_iff.mp hz) (neg_pos.mp h).ne
    · intro u _ _; exact neg_nonneg.mpr (hc u)
    · intro u h0 h1; exact neg_pos.mpr (hv u h0 h1)
  exact ⟨q,hq,(hweak p hp).trans (hweak q (fun u ↦ (hq u).le)).symm⟩

end BelgianChocolate.SecondAnnulusTopology

namespace BelgianChocolate.SecondAnnulusTopology
open Complex Metric Set unitInterval BelgianChocolate.SourceDiskPaths BelgianChocolate.FirstAnnulusPaths

noncomputable def minusRightApproach {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    Path (scaledBasepoint ht ht') (minusRound ht ht' quarter) :=
  (minusTail ht ht').trans (((minusRound ht ht').subpath 0 quarter).cast (minusRound ht ht').source.symm rfl)

noncomputable def minusLeftApproach {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    Path (scaledBasepoint ht ht') (minusRound ht ht' threeQuarters) :=
  (minusTail ht ht').trans (((minusRound ht ht').subpath threeQuarters 1).cast
    rfl (minusRound ht ht').target.symm).symm

theorem minusRound_quarter {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) : (minusRound ht ht' quarter : ℂ) = 6/5 := by
  change circleMap 1 (1/5) (-(Real.pi / 2) + 2*Real.pi*(1/4)) = _
  rw [show -(Real.pi / 2) + 2 * Real.pi * (1 / 4) = 0 by ring]
  norm_num [circleMap]

theorem minusRound_threeQuarters {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    (minusRound ht ht' threeQuarters : ℂ) = 4/5 := by
  change circleMap 1 (1/5) (-(Real.pi / 2) + 2*Real.pi*(3/4)) = _
  rw [show -(Real.pi / 2) + 2 * Real.pi * (3 / 4) = Real.pi by ring]
  norm_num [circleMap, Complex.exp_pi_mul_I]

private theorem minusRound_im_eq_zeroRound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (u : I) :
    (minusRound ht ht' u:ℂ).im = (round ht ht' (p:=0) (Or.inl rfl) u:ℂ).im := by
  change (circleMap 1 (1/5) _).im = (circleMap 0 (1/5) _).im; simp [circleMap]

theorem minusRightApproach_im_nonpos {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (u : I) :
    (minusRightApproach ht ht' u:ℂ).im ≤ 0 := by
  apply path_trans_property (P:=fun z : scaledDisk t ↦ (z:ℂ).im ≤ 0)
  · exact fun v ↦ (minus_tail_mem ht ht' v).2.le
  · intro v
    rw [show ((((minusRound ht ht').subpath 0 quarter).cast
        (minusRound ht ht').source.symm rfl v : scaledDisk t):ℂ).im =
      (((round ht ht' (p:=0) (Or.inl rfl)).subpath 0 quarter v:cutDomain t):ℂ).im
      from minusRound_im_eq_zeroRound ht ht' (Icc.convexComb 0 quarter v)]
    exact round_initial_subpath_im_nonpos ht ht' (Or.inl rfl) v

theorem minusLeftApproach_im_nonpos {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (u : I) :
    (minusLeftApproach ht ht' u:ℂ).im ≤ 0 := by
  apply path_trans_property (P:=fun z : scaledDisk t ↦ (z:ℂ).im ≤ 0)
  · exact fun v ↦ (minus_tail_mem ht ht' v).2.le
  · intro v
    exact (minusRound_im_eq_zeroRound ht ht' (Icc.convexComb threeQuarters 1 (unitInterval.symm v))).trans_le
      (round_final_subpath_im_nonpos ht ht' (Or.inl rfl) (unitInterval.symm v))

theorem minusUpper_im_nonneg {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (u : I) :
    0 ≤ (((minusRound ht ht').subpath quarter threeQuarters u:scaledDisk t):ℂ).im := by
  apply le_of_le_of_eq _ (minusRound_im_eq_zeroRound ht ht' (Icc.convexComb quarter threeQuarters u)).symm
  change 0 ≤ (((round ht ht' (p:=0) (Or.inl rfl)).subpath quarter threeQuarters u : cutDomain t):ℂ).im
  rw [round_upper_subpath_im]
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.2.2 Real.pi_pos.le))

open Path.Homotopic.Quotient in
theorem minus_homotopic_approaches {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) : (scaledGammaMinus ht ht').Homotopic
      (((minusRightApproach ht ht').trans ((minusRound ht ht').subpath quarter threeQuarters)).trans
        (minusLeftApproach ht ht').symm) := by
  let rou := minusRound ht ht'
  let ini := (rou.subpath 0 quarter).cast rou.source.symm rfl
  let top := rou.subpath quarter threeQuarters
  let fin := (rou.subpath threeQuarters 1).cast rfl rou.target.symm
  have hs := ((Path.Homotopic.subpath_trans_subpath rou 0 quarter threeQuarters).hcomp
    (Path.Homotopic.refl _)).trans (Path.Homotopic.subpath_trans_subpath rou 0 threeQuarters 1)
  have h : ((ini.trans top).trans fin).Homotopic rou := by
    have hsub := hs.pathCast rou.source.symm rou.target.symm
    rw [Path.subpath_zero_one] at hsub
    convert hsub using 1 <;> exact Path.ext (by rfl)
  have h' := ((Path.Homotopic.refl (minusTail ht ht')).hcomp h.symm).hcomp
    (Path.Homotopic.refl (minusTail ht ht').symm)
  apply h'.trans
  apply eq.mp
  simp only [minusRightApproach, minusLeftApproach, Path.trans_symm, Path.symm_symm,
    mk_trans, ← trans_assoc, ini, top, fin, rou]

end BelgianChocolate.SecondAnnulusTopology

namespace BelgianChocolate.SecondAnnulusTopology
open Complex Metric Set unitInterval BelgianChocolate.SourceDiskPaths
open BelgianChocolate.FirstAnnulus (positiveCircleLoop halfTurn)
open BelgianChocolate.FirstAnnulusPaths (path_trans_property)

open Path.Homotopic.Quotient in
/-- Regrouping two based peripheral factors replaces their common inner
approach by its representative in the real gap. -/
theorem join_based_bridges {X : Type*} [TopologicalSpace X] {o r l r' l' : X}
    (A : Path o r) (U : Path r l) (B : Path o l)
    (A' : Path o r') (U' : Path r' l') (B' : Path o l') (M : Path l r') (hM : (B.symm.trans A').Homotopic M) :
    (((A.trans U).trans B.symm).trans ((A'.trans U').trans B'.symm)).Homotopic
      ((A.trans ((U.trans M).trans U')).trans B'.symm) := by
  apply eq.mp
  have hm := eq.mpr hM
  simp only [mk_trans, mk_symm] at hm; simp only [mk_trans, mk_symm, ← trans_assoc]
  rw [trans_assoc _ (mk B).symm (mk A'), hm]

open Path.Homotopic.Quotient in
private theorem based_bridge_conjugate {X : Type*} [TopologicalSpace X] {o a b : X}
    (A : Path o a) (U : Path a b) (B : Path o b) (γ : Path a a) (h : (U.trans (B.symm.trans A)).Homotopic γ) :
    ((A.trans U).trans B.symm).Homotopic ((A.trans γ).trans A.symm) := by
  apply eq.mp
  have hc := eq.mpr h
  simp only [mk_trans, mk_symm] at hc ⊢
  rw [← hc]; simp only [← trans_assoc, trans_assoc _ (mk A) (mk A).symm, trans_symm, trans_refl]

/-- If the upper bridge and the two lower approaches have the actual outer
gate coordinates, the resulting based word is a conjugate of the reference circle. -/
theorem based_reference_of_bridge {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {o a b : scaledDisk t} (ha : (a:ℂ)=6/5) (hb : (b:ℂ)=-6/5) (A : Path o a) (U : Path a b) (B : Path o b)
    (hA : ∀ u, (A u:ℂ).im ≤ 0) (hU : ∀ u, 0 ≤ (U u:ℂ).im) (hB : ∀ u, (B u:ℂ).im ≤ 0) :
    ∃ tail : Path o (referenceCircle ht ht' 1), ((A.trans U).trans B.symm).Homotopic
      ((tail.trans (referenceLoop ht ht')).trans tail.symm) := by
  let γ := referenceLoop ht ht'
  have hg := referenceLoop_gate_values ht ht'
  have h₀ : γ 0 = a := Subtype.ext (hg.1.trans ha.symm)
  have hL : γ halfTurn = b := Subtype.ext (hg.2.1.trans hb.symm)
  have hR : a = referenceCircle ht ht' 1 := h₀.symm.trans γ.source
  clear h₀
  subst a
  let V := B.symm.trans A
  have hV (u : I) : (V u:ℂ).im ≤ 0 := path_trans_property (P:=fun z : scaledDisk t ↦ (z:ℂ).im ≤ 0)
      (p:=B.symm) (q:=A) (fun v ↦ hB (unitInterval.symm v)) hA u
  have hc := reference_class_of_weak_half_paths ht ht' (U.cast γ.source hL)
    (V.cast hL γ.target) (fun u _ _ ↦ hU u) (fun u _ _ ↦ hV u)
  have hc' := hc.pathCast γ.source.symm γ.target.symm
  have h : (U.trans V).Homotopic γ := by convert hc' using 1 <;> exact Path.ext (by rfl)
  exact ⟨A,based_bridge_conjugate A U B γ h⟩

end BelgianChocolate.SecondAnnulusTopology

namespace BelgianChocolate.SecondAnnulusTopology
open Complex Metric Set unitInterval BelgianChocolate.FirstAnnulusPaths BelgianChocolate.SourceDiskPaths

/-- The three *specified* positive peripheral loops in manuscript execution
order give a transported positive turn around the three punctures. -/
theorem scaledTripleWord_reference {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    ∃ tail : Path (scaledBasepoint ht ht') (referenceCircle ht ht' 1), (scaledTripleWord ht ht').Homotopic
        ((tail.trans (referenceLoop ht ht')).trans tail.symm) := by
  let inc := cutInclusion t
  let A := minusRightApproach ht ht'
  let B := minusLeftApproach ht ht'
  let U := (minusRound ht ht').subpath quarter threeQuarters
  let A' := (rightApproach ht ht' (p:=0) (Or.inl rfl)).map inc.continuous
  let B' := (leftApproach ht ht' (p:=-1) (Or.inr rfl)).map inc.continuous
  let U' := (upperBridge ht ht').map inc.continuous
  have hA' (u : I) : (A' u:ℂ).im ≤ 0 := rightApproach_im_nonpos ht ht' (p:=0) (Or.inl rfl) u
  have hB' (u : I) : (B' u:ℂ).im ≤ 0 := leftApproach_im_nonpos ht ht' (p:=-1) (Or.inr rfl) u
  have hU' (u : I) : 0 ≤ (U' u:ℂ).im := upperBridge_im_nonneg ht ht' u
  have hmiddle (u : I) : ((B.symm.trans A') u:ℂ).im ≤ 0 :=
    path_trans_property (P:=fun z : scaledDisk t ↦ (z:ℂ).im ≤ 0) (p:=B.symm) (q:=A')
      (fun v ↦ minusLeftApproach_im_nonpos ht ht' (unitInterval.symm v)) hA' u
  have hright : (inc (round ht ht' (p:=0) (Or.inl rfl) quarter):ℂ)=1/5 := by
    change (round ht ht' (p:=0) (Or.inl rfl) quarter:ℂ)=1/5
    rw [round_quarter, zero_add]
  obtain ⟨M,hM,hm⟩ := lower_gap_homotopic_real ht ht'
    (minusRound_threeQuarters ht ht') hright (B.symm.trans A') hmiddle
  let top := (U.trans M).trans U'
  have htop (u : I) : 0 ≤ (top u:ℂ).im :=
    path_trans_property (P:=fun z : scaledDisk t ↦ 0 ≤ (z:ℂ).im) (p:=U.trans M) (q:=U')
      (path_trans_property (P:=fun z : scaledDisk t ↦ 0 ≤ (z:ℂ).im) (p:=U) (q:=M)
        (minusUpper_im_nonneg ht ht') (fun v ↦ (hM v).ge)) hU' u
  have hleft : (inc (round ht ht' (p:=-1) (Or.inr rfl) threeQuarters):ℂ)=-6/5 := by
    change (round ht ht' (p:=-1) (Or.inr rfl) threeQuarters:ℂ)=-6/5
    rw [round_threeQuarters]; norm_num
  obtain ⟨tail,htail⟩ := based_reference_of_bridge ht ht' (minusRound_quarter ht ht') hleft
    A top B' (minusRightApproach_im_nonpos ht ht') htop hB'
  have hpair : ((scaledGammaZero ht ht').trans (scaledGammaPlus ht ht')).Homotopic
      ((A'.trans U').trans B'.symm) := by
    rw [← scaled_pairWord]
    simpa only [A', U', B', inc, scaledBasepoint, Path.map_trans, ← Path.map_symm] using
      (pairWord_homotopic_upperBridge ht ht').map inc
  have hregroup : (scaledTripleWord ht ht').Homotopic ((scaledGammaMinus ht ht').trans
      ((scaledGammaZero ht ht').trans (scaledGammaPlus ht ht'))) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp only [scaledTripleWord, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  exact ⟨tail,hregroup.trans (((minus_homotopic_approaches ht ht').hcomp hpair).trans
    ((join_based_bridges A U B A' U' B' M hm).trans htail))⟩

end BelgianChocolate.SecondAnnulusTopology

/-! Trace normalization from the marked three-letter word in the full punctured disk. -/

namespace BelgianChocolate.SecondAnnulus

open Complex Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups
open BelgianChocolate.FirstAnnulus (positiveCircleLoop zeroGenerator oneGenerator)
open BelgianChocolate.FirstAnnulusTransport (deck_labels_trans)
open BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio
open BelgianChocolate.SecondAnnulusTopology (referenceCircle referenceLoop)

/-- A deck label of the marked word at a chosen lift is the same label at the lift
reached by following its geometric tail to the true elliptical strip center. -/
theorem center_label_of_tailed_word {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {b : scaledDisk t} (word : Path b b) (f : C(scaledDisk t, ({0,1}ᶜ : Set ℂ)))
    (hword : ∃ q : Path b (stripCenterCircle ht ht' 1),
      ((q.trans (positiveCircleLoop.map (stripCenterCircle ht ht').continuous)).trans q.symm).Homotopic word)
    (e : lambdaPunctured ⁻¹' {f b}) (g : gammaTwoProjective)
    (hlabel : lambdaPunctured_isCoveringMap.monodromy (.mk (word.map f.continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ g e) :
    ∃ e' : lambdaPunctured ⁻¹' {f (stripCenterCircle ht ht' 1)},
      lambdaPunctured_isCoveringMap.monodromy (.mk (imageCenterLoop ht ht' f)) e' =
        lambdaPunctured_quotientCovering.toPermFiber _ g e' := by
  obtain ⟨q,hq⟩ := hword
  let r := q.map f.continuous
  let δ := imageCenterLoop ht ht' f
  let W := word.map f.continuous
  have hmap : ((r.trans δ).trans r.symm).Homotopic W := by
    simpa only [r,δ,W,imageCenterLoop,Path.map_trans,← Path.map_symm] using hq.map f
  have heq := Path.Homotopic.Quotient.eq.mpr hmap
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm] at heq
  have hsq := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk r)) heq
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at hsq
  let hp := lambdaPunctured_isCoveringMap
  let e' := hp.monodromy (.mk r) e
  refine ⟨e',?_⟩
  have h := congrArg (fun v => hp.monodromy v e) hsq
  simp only [hp.monodromy_trans_apply] at h
  change hp.monodromy (.mk δ) e' = _
  rw [show hp.monodromy (.mk δ) e' = hp.monodromy (.mk r) (hp.monodromy (.mk W) e) from h,
    show hp.monodromy (.mk W) e = _ from hlabel, lambdaPunctured_quotientCovering.monodromy_toPermFiber]

/-- The reflected negative source puncture, as an element of the effective deck group. -/
def reflectedDeck (n : ℤ) : gammaTwoProjective :=
  ⟨sl2zToPSL2R (reflectedGenerator n), reflectedGenerator n, reflectedGenerator_mem_gammaTwo n, rfl⟩

/-- The three peripheral labels are based at one lift and compose in source traversal order. -/
theorem scaledTripleWord_label {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (f : C(scaledDisk t, ({0,1}ᶜ : Set ℂ)))
    (e : lambdaPunctured ⁻¹' {f (scaledBasepoint ht ht')}) (n : ℤ)
    (hm : lambdaPunctured_isCoveringMap.monodromy (.mk ((scaledGammaMinus ht ht').map f.continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ (reflectedDeck n) e)
    (hz : lambdaPunctured_isCoveringMap.monodromy (.mk ((scaledGammaZero ht ht').map f.continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e)
    (hp : lambdaPunctured_isCoveringMap.monodromy (.mk ((scaledGammaPlus ht ht').map f.continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ oneCuspDeck e) :
    lambdaPunctured_isCoveringMap.monodromy (.mk ((scaledTripleWord ht ht').map f.continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ (reflectedDeck n * zeroCuspDeck * oneCuspDeck) e := by
  have hp₁ := deck_labels_trans lambdaPunctured_quotientCovering _ _ _ _ _ hm hz
  have hp₂ := deck_labels_trans lambdaPunctured_quotientCovering _ _ _ _ _ hp₁ hp
  simpa only [scaledTripleWord,Path.map_trans] using hp₂

theorem tripleMatrix_projective (n : ℤ) : sl2zToPSL2R (tripleMatrix n) =
    ((reflectedDeck n * zeroCuspDeck * oneCuspDeck : gammaTwoProjective) : PSL(2,ℝ)) := by
  simp only [tripleMatrix, map_mul, Subgroup.coe_mul]; rfl

/-- Derive the odd-index exclusion on the explicit Joukowski annulus using its established based
three-letter class and three individual deck labels at one lift. -/
theorem r19_one_of_three_peripheral_labels {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (scaledDisk t)) (hm : MapsTo φ (scaledDisk t) ({0,1}ᶜ : Set ℂ))
    (e : lambdaPunctured ⁻¹' {scaledCompetitor φ hd hm (scaledBasepoint ht ht')}) {n : ℤ} (hn : Odd n)
    (hminus : lambdaPunctured_isCoveringMap.monodromy (.mk
      ((scaledGammaMinus ht ht').map (scaledCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ (reflectedDeck n) e)
    (hzero : lambdaPunctured_isCoveringMap.monodromy (.mk
      ((scaledGammaZero ht ht').map (scaledCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e)
    (hplus : lambdaPunctured_isCoveringMap.monodromy (.mk
      ((scaledGammaPlus ht ht').map (scaledCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ oneCuspDeck e) :
    n = 1 := by
  let f := scaledCompetitor φ hd hm
  obtain ⟨q,hq⟩ := SecondAnnulusTopology.scaledTripleWord_reference ht ht'
  have hword := stripCenter_word_of_reference_word ht ht' (scaledTripleWord ht ht') ⟨q,hq.symm⟩
  have htr := scaledTripleWord_label ht ht' f e n hminus hzero hplus
  obtain ⟨e', he'⟩ := center_label_of_tailed_word ht ht' _ f hword e _ htr
  apply r19_one_of_actual_center_monodromy ht ht' hd hm e' hn
  rw [show lambdaPunctured_isCoveringMap.monodromy (.mk (imageCenterLoop ht ht' f)) e' = _
    from he', tripleMatrix_projective]
  rfl

end BelgianChocolate.SecondAnnulus
