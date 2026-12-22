import Goldberg.Chocolate.ModularLambdaCuspMonodromy
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import Mathlib.Tactic.Ring
import Goldberg.Chocolate.SecondAnnulusMarking

/-! Enlarging the upper half disk across the open real intervals keeps the
positive marked circle as the only peripheral generator. -/

namespace BelgianChocolate.MarkedAxisSlit
open Complex Metric Set Topology unitInterval BelgianChocolate.SourceDiskPaths

/-- The unit disk cut along its downward imaginary radius. -/
def slit : Set ℂ := {z | ‖z‖ < 1 ∧ (z.re ≠ 0 ∨ 0 < z.im)}

abbrev Domain (t : ℝ) := ↥(slit \ {UpperHalfDisk.puncture t})

theorem isOpen_slit : IsOpen slit := by
  change IsOpen ({z : ℂ | ‖z‖ < 1} ∩ ({z : ℂ | z.re ≠ 0} ∪ {z : ℂ | 0 < z.im}))
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_ne_fun continuous_re continuous_const).union (isOpen_lt continuous_const continuous_im))

instance (t : ℝ) : LocallyPathConnectedSpace (Domain t) :=
  (isOpen_slit.sdiff isClosed_singleton).locallyPathConnectedSpace

theorem slit_star {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : StarConvex ℝ (UpperHalfDisk.puncture t) slit := by
  intro z hz a b ha hb hab
  have hP := UpperHalfDisk.puncture_mem ht ht1
  have hn : a • UpperHalfDisk.puncture t + b • z ∈ ball (0:ℂ) 1 :=
    (convex_ball (0:ℂ) 1) (mem_ball_zero_iff.mpr hP.1) (mem_ball_zero_iff.mpr hz.1) ha hb hab
  refine ⟨mem_ball_zero_iff.mp hn,?_⟩
  by_cases hb₀ : b = 0
  · subst b
    have ha₁ : a=1 := by linarith
    simpa [ha₁] using Or.inr hP.2
  have hr : (a • UpperHalfDisk.puncture t + b • z).re = b*z.re := by
    simp [UpperHalfDisk.puncture,Complex.real_smul,Complex.mul_re,Complex.mul_im]
  have hi : (a • UpperHalfDisk.puncture t + b • z).im = a*t+b*z.im := by
    simp [UpperHalfDisk.puncture,Complex.real_smul,Complex.mul_re,Complex.mul_im]
  rcases hz.2 with hx|hx
  · exact Or.inl (hr.trans_ne (mul_ne_zero hb₀ hx))
  · exact Or.inr (hi.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg ha ht.le) (mul_pos (lt_of_le_of_ne hb (Ne.symm hb₀)) hx))

theorem upper_subset_slit : UpperHalfDisk.domain ⊆ slit := fun _ hz ↦ ⟨hz.1,Or.inr hz.2⟩

theorem slit_subset_source {t : ℝ} (ht : 0 < t) : slit \ {UpperHalfDisk.puncture t} ⊆ sourceDisk t := by
  rintro z ⟨hz,hp⟩
  refine ⟨hz.1,?_,hp,?_⟩
  · rintro rfl
    rcases hz.2 with h|h <;> simp at h
  · rintro rfl
    rcases hz.2 with h|h <;> simp at h
    linarith

noncomputable def inclusion {t : ℝ} (ht : 0 < t) : C(Domain t,sourceDisk t) :=
  ⟨fun z ↦ ⟨z,slit_subset_source ht z.property⟩,Continuous.subtype_mk continuous_subtype_val _⟩

theorem mem_of_im_nonneg {t : ℝ} (z : sourceDisk t) (h : 0 ≤ (z:ℂ).im) :
    (z:ℂ) ∈ slit \ {UpperHalfDisk.puncture t} := by
  refine ⟨⟨z.property.1,?_⟩,z.property.2.2.1⟩
  by_cases hr : (z:ℂ).re=0
  · right
    apply lt_of_le_of_ne h
    intro he
    exact z.property.2.1 (Complex.ext (by simpa using hr) (by simpa using he.symm))
  · exact Or.inl hr

theorem sphere_subset {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    sphere (UpperHalfDisk.puncture t) (t/5) ⊆ slit := by
  intro z hz
  have hn : ‖z-UpperHalfDisk.puncture t‖=t/5 := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hp : ‖UpperHalfDisk.puncture t‖=t := by simp [UpperHalfDisk.puncture,abs_of_pos ht]
  have hb := norm_add_le (z-UpperHalfDisk.puncture t) (UpperHalfDisk.puncture t)
  rw [sub_add_cancel,hn,hp] at hb
  have hi := (z-UpperHalfDisk.puncture t).abs_im_le_norm
  have him : (UpperHalfDisk.puncture t).im=t := by simp [UpperHalfDisk.puncture]
  rw [hn,Complex.sub_im,him] at hi; exact ⟨by linarith,Or.inr (by linarith [(abs_le.mp hi).1])⟩

noncomputable def basepoint {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) : Domain t :=
  ⟨sourceBasepoint ht ht', mem_of_im_nonneg _ (by rw [sourceBasepoint_coe]; norm_num)⟩

/-- A physical path in the closed upper half disk is also a path in the
open slit disk, including points on the real intervals. -/
noncomputable def restrictPath {t : ℝ} {a b : sourceDisk t} (p : Path a b)
    (h : ∀ u, (p u:ℂ) ∈ slit \ {UpperHalfDisk.puncture t})
    {a' b' : Domain t} (ha : (a':ℂ)=(a:ℂ)) (hb : (b':ℂ)=(b:ℂ)) : Path a' b' where
  toFun u := ⟨p u,h u⟩
  continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
  source' := by apply Subtype.ext; simpa using ha.symm
  target' := by apply Subtype.ext; simpa using hb.symm

theorem plus_paths {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    ∃ (c : Domain t) (T : Path (basepoint ht ht') c) (R : Path c c),
      (∀ u, (R u:ℂ)=circleMap (UpperHalfDisk.puncture t) (t/5) (Real.pi+2*Real.pi*(u:ℝ))) ∧
      (((T.trans R).trans T.symm).map (inclusion ht).continuous) = sourceGammaPlus ht ht' := by
  obtain ⟨c,T,R,hT,hR,hword⟩ := sourceGammaPlus_directed ht ht'
  have hTail (u : I) : 0 ≤ (T u:ℂ).im := by
    rw [hT,AffineMap.lineMap_apply_module]
    simp [Complex.real_smul,Complex.mul_im,Complex.sub_im]; exact mul_nonneg u.2.1 ht.le
  have hRound (u : I) : (R u:ℂ) ∈ slit \ {UpperHalfDisk.puncture t} :=
    ⟨sphere_subset ht ht' (hR u ▸ circleMap_mem_sphere _ (by positivity) _), (R u).property.2.2.1⟩
  let c' : Domain t := ⟨c,by simpa using hRound 0⟩
  let T' : Path (basepoint ht ht') c' := restrictPath T (fun u ↦ mem_of_im_nonneg _ (hTail u)) rfl rfl
  let R' : Path c' c' := restrictPath R hRound rfl rfl
  refine ⟨c',T',R',hR,?_⟩
  have hT' : T'.map (inclusion ht).continuous = T := by apply Path.ext; rfl
  have hR' : R'.map (inclusion ht).continuous = R := by apply Path.ext; rfl
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,hT',hR']; exact hword.symm

end BelgianChocolate.MarkedAxisSlit

/-! Compute both marked real intervals by lifting one common upper continuation. -/
namespace BelgianChocolate.MarkedAxisTransport
open Complex Set Metric Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate
open BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio
open BelgianChocolate.ModularLambdaReflection

/-- A level-two translation followed by modular reflection fixes exactly one vertical line. -/
theorem axisReflection_fixed_iff (n : ℤ) (τ : ℍ) : deckReflection (cuspPeriod ^ n) τ = τ ↔ τ.re = (n:ℝ) := by
  have h : ((deckReflection (cuspPeriod ^ n) τ:ℍ):ℂ) = (((2*(n:ℝ):ℝ):ℂ) - (starRingEnd ℂ) (τ:ℂ)) := by
    change ((cuspPeriod ^ n • (J • τ) : ℍ):ℂ) = _
    rw [cuspPeriod_zpow_smul]
    change (((2*(n:ℝ):ℝ):ℂ) + ((J • τ : ℍ):ℂ)) = _
    rw [UpperHalfPlane.coe_J_smul,sub_eq_add_neg]
  constructor
  · intro he
    rw [he] at h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at hr
    change τ.re = 2*(n:ℝ) - τ.re at hr; linarith
  · intro hr
    apply UpperHalfPlane.ext
    rw [h]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.conj_re]
      change 2*(n:ℝ)-τ.re = τ.re; linarith
    · simp

/-- Along an arbitrary real-valued target path, the actual lambda lift stays
on its initial integer vertical line. -/
theorem liftPath_re_of_real {a b : ({0,1}ᶜ : Set ℂ)} (α : Path a b)
    (hα : ∀ u, (α u:ℂ).im = 0) (e : lambdaPunctured ⁻¹' {a}) (n : ℤ)
    (he : (e:ℍ).re = (n:ℝ)) (u : unitInterval) :
    (lambdaPunctured_isCoveringMap.liftPath α (e:ℍ) (α.source.trans e.property.symm) u).re = (n:ℝ) := by
  let hp := lambdaPunctured_isCoveringMap
  let H := hp.liftPath α (e:ℍ) (α.source.trans e.property.symm)
  let R := deckReflection (cuspPeriod ^ n)
  have hproj : lambdaPunctured ∘ (R ∘ H) = lambdaPunctured ∘ H := by
    funext v
    change lambdaPunctured (deckReflection (cuspPeriod^n) (H v)) = lambdaPunctured (H v)
    rw [lambdaPunctured_deckReflection]
    have hh := congrFun (hp.liftPath_lifts α (e:ℍ) (α.source.trans e.property.symm)) v
    change lambdaPunctured (H v) = α v at hh
    rw [hh]
    apply Subtype.ext
    change (starRingEnd ℂ) (α v:ℂ) = (α v:ℂ)
    apply Complex.ext <;> simp [hα v]
  have hfix : R (H 0) = H 0 := by
    change deckReflection (cuspPeriod^n) (hp.liftPath α (e:ℍ) _ 0) = hp.liftPath α (e:ℍ) _ 0
    rw [hp.liftPath_zero]; exact (axisReflection_fixed_iff n _).mpr he
  have hRH := hp.eq_of_comp_eq (R.continuous.comp H.continuous) H.continuous hproj 0 hfix
  exact (axisReflection_fixed_iff n _).mp (congrFun hRH u)

theorem real_mem_sourceDisk {t x : ℝ} (ht : 0 < t) (hx : |x| < 1) (h₀ : x ≠ 0) : (x:ℂ) ∈ sourceDisk t := by
  refine ⟨by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx, by exact_mod_cast h₀, ?_, ?_⟩
  all_goals intro h; have hi := congrArg Complex.im h; simp at hi; linarith

noncomputable def realIntervalPath {t l r : ℝ} (hI : ∀ x ∈ Ioo l r, (x:ℂ) ∈ sourceDisk t)
    {a b : sourceDisk t} {x y : ℝ} (ha : (a:ℂ)=(x:ℂ)) (hb : (b:ℂ)=(y:ℂ))
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) : Path a b where
  toFun u := ⟨((AffineMap.lineMap x y (u:ℝ) : ℝ):ℂ), hI _ ((convex_Ioo l r).lineMap_mem hx hy u.property)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by apply Subtype.ext; simpa using ha.symm
  target' := by apply Subtype.ext; simpa using hb.symm

set_option maxHeartbeats 600000 in
/-- In physical coordinates, transport from the normalized common lift at
−1/2 along the negative segment lands on the curved marked edge. -/

theorem negative_source_marking {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    (hre : ∀ x ∈ Ioo (-1:ℝ) 0, (f (x:ℂ)).im = 0)
    (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')})
    (he : (e:ℍ).re=1) (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 0) :
    ∃ (a : sourceDisk t) (p : Path (sourceBasepoint ht ht') a), (a:ℂ)=(x:ℂ) ∧ (∀ u, (p u:ℂ).im=0) ∧
      let τ := (lambdaPunctured_isCoveringMap.monodromy (.mk (p.map (sourceMap hf).continuous)) e : ℍ)
      τ.re=1 ∧ MarkedRealAxis.cusp (τ:ℂ) ∈ MarkedRealAxis.curvedEdge := by
  have hI (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 0) : (s:ℂ) ∈ sourceDisk t :=
    real_mem_sourceDisk ht (abs_lt.mpr ⟨hs.1,by linarith [hs.2]⟩) hs.2.ne
  let a : sourceDisk t := ⟨x,hI x hx⟩
  have hb : (sourceBasepoint ht ht':ℂ)=((-1/2:ℝ):ℂ) := by rw [sourceBasepoint_coe]; norm_num
  let p := realIntervalPath hI hb (a:=sourceBasepoint ht ht') (b:=a) (y:=x) rfl
    (show (-1/2:ℝ) ∈ Ioo (-1:ℝ) 0 by constructor <;> norm_num) hx
  let α := p.map (sourceMap hf).continuous
  have hα (u : unitInterval) : (α u:ℂ).im=0 := hre _ ((convex_Ioo (-1:ℝ) 0).lineMap_mem (x:=(-1/2:ℝ)) (y:=x)
      (by constructor <;> norm_num) hx u.property)
  have hh := liftPath_re_of_real α hα e 1 (by simpa using he) 1
  let τ := (lambdaPunctured_isCoveringMap.monodromy (.mk α) e : ℍ)
  have hτ : τ.re=1 := by simpa only [τ,lambdaPunctured_isCoveringMap.coe_monodromy_mk,Int.cast_one] using hh
  refine ⟨a,p,rfl,fun _ ↦ rfl,hτ,?_⟩
  let vals (y : ℝ) : ℂ := if y < 0 then (τ:ℂ) else Complex.I
  have hn (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 0) : (vals y).re=1 ∧ 0 < (vals y).im := by
    simp only [vals,ite_eq_left hy.2]; exact ⟨hτ,τ.im_pos⟩
  have hp (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : (vals y).re=0 ∧ 0 < (vals y).im := by simp [vals,not_lt.mpr hy.1.le]
  simpa only [vals,ite_eq_left hx.2] using (MarkedRealAxis.marked_real_axes hn hp).1 x hx

end BelgianChocolate.MarkedAxisTransport

namespace BelgianChocolate.MarkedAxisTransport
open Complex Metric Set unitInterval
open scoped ComplexConjugate
open BelgianChocolate.SourceDiskPaths
open BelgianChocolate.FirstAnnulus (halfTurn)
open BelgianChocolate.FirstAnnulusPaths (path_trans_property)

open Path.Homotopic.Quotient in
/-- Splitting the actual positive zero circle in physical coordinates gives two
paths from −1/2 to +t/5. The outward upper path is the reflection of the lower,
and the lower path followed by the reversed upper path has the prescribed zero label. -/
theorem source_zero_half_paths {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    ∃ (a : sourceDisk t) (U L : Path (sourceBasepoint ht ht') a), (a:ℂ)=((t/5:ℝ):ℂ) ∧
      (∀ u, 0 ≤ (U u:ℂ).im) ∧ (∀ u, (L u:ℂ) = conj (U u:ℂ)) ∧
      (L.trans U.symm).Homotopic (sourceGammaZero ht ht') := by
  obtain ⟨c,T,R,hT,hR,hword⟩ := sourceGammaZero_directed ht ht'
  let a := R halfTurn
  let lo := (R.subpath 0 halfTurn).cast R.source.symm rfl
  let hi := (R.subpath halfTurn 1).cast rfl R.target.symm
  let L := T.trans lo
  let U := T.trans hi.symm
  refine ⟨a,U,L,?_,?_,?_,?_⟩
  · change (R halfTurn:ℂ)=_
    rw [hR]
    change circleMap 0 (t/5) (Real.pi+2*Real.pi*(1/2))=_
    rw [show Real.pi+2*Real.pi*(1/2)=0+2*Real.pi by ring,periodic_circleMap]
    simp [circleMap]
  · have hTreal (v : I) : (T v:ℂ).im=0 := by
      rw [hT,AffineMap.lineMap_apply_module]; simp [Complex.real_smul,Complex.mul_im]
    have hHi (v : I) : 0 ≤ (hi.symm v:ℂ).im := by
      change 0 ≤ (R (Icc.convexComb halfTurn 1 (unitInterval.symm v)):ℂ).im
      rw [hR,circleMap_zero_im,Icc.coe_convexComb]
      apply mul_nonneg (by positivity)
      rw [← Real.sin_sub_two_pi]
      change 0 ≤ Real.sin (Real.pi + 2*Real.pi*((1-(1-(v:ℝ)))*(1/2)+(1-(v:ℝ))*1)-2*Real.pi)
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;>
        nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le v.2.1,
          mul_nonneg Real.pi_pos.le (sub_nonneg.mpr v.2.2)]
    exact path_trans_property (P:=fun z : sourceDisk t ↦ 0 ≤ (z:ℂ).im) (p:=T) (q:=hi.symm)
      (fun v ↦ (hTreal v).ge) hHi
  · intro u
    change ((T.trans lo) u:ℂ)=conj ((T.trans hi.symm) u:ℂ)
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rw [hT,AffineMap.lineMap_apply_module]
      simp [Complex.real_smul, map_ofNat]
    · change (R (Icc.convexComb 0 halfTurn _):ℂ) =
        conj (R (Icc.convexComb halfTurn 1 (unitInterval.symm _)):ℂ)
      rw [hR,hR,conj_circleMap,map_zero, Icc.coe_convexComb,Icc.coe_convexComb]
      generalize (⟨2 * (u:ℝ) - 1, _⟩ : I) = v
      change circleMap 0 (t/5) (Real.pi+2*Real.pi*((1-(v:ℝ))*0+(v:ℝ)*(1/2))) =
        circleMap 0 (t/5) (-(Real.pi+2*Real.pi*((1-(1-(v:ℝ)))*(1/2)+(1-(v:ℝ))*1)))
      rw [show Real.pi+2*Real.pi*((1-(v:ℝ))*0+(v:ℝ)*(1/2)) =
        -(Real.pi+2*Real.pi*((1-(1-(v:ℝ)))*(1/2)+(1-(v:ℝ))*1))+2*Real.pi+2*Real.pi by ring,
        periodic_circleMap,periodic_circleMap]
  · have h := (Path.Homotopic.subpath_trans_subpath R 0 halfTurn 1).pathCast
      R.source.symm R.target.symm
    rw [Path.subpath_zero_one] at h
    have hc : (lo.trans hi).Homotopic R := by convert h using 1 <;> exact Path.ext (by rfl)
    rw [hword]
    apply eq.mp
    have hq := eq.mpr hc
    simp only [mk_trans] at hq
    simp only [L,U,Path.trans_symm,Path.symm_symm,mk_trans,mk_symm,← hq,trans_assoc]

end BelgianChocolate.MarkedAxisTransport

namespace BelgianChocolate.MarkedAxisTransport
open Complex Set Metric Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate
open BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio
open BelgianChocolate.ModularLambdaReflection

private theorem cuspPeriod_eq_zeroCuspDeck : cuspPeriod = zeroCuspDeck := by
  apply Subtype.ext
  change sl2zToPSL2R (ModularGroup.T ^ (2:ℤ)) = sl2zToPSL2R BelgianChocolate.FirstAnnulus.zeroGenerator
  rw [BelgianChocolate.FirstAnnulus.zeroGenerator_eq_T_sq]; rfl

/-- Reflecting a path with two real endpoints transports the corrected
reflection of its initial lift to the corrected reflection of its final lift. -/
theorem reflected_path_endpoint {a b : ({0,1}ᶜ : Set ℂ)}
    (α β : Path a b) (e : lambdaPunctured ⁻¹' {a}) (g : gammaTwoProjective) (hfix : deckReflection g (e:ℍ) = e)
    (href : ∀ u, (β u:ℂ) = conj (α u:ℂ)) :
    (lambdaPunctured_isCoveringMap.monodromy (.mk β) e:ℍ) =
      deckReflection g (lambdaPunctured_isCoveringMap.monodromy (.mk α) e:ℍ) := by
  let hp := lambdaPunctured_isCoveringMap
  let Γ := hp.liftPath α (e:ℍ) (α.source.trans e.property.symm)
  let Δ := (deckReflection g).comp Γ
  have hproj : lambdaPunctured ∘ Δ = β := by
    funext u
    change lambdaPunctured (deckReflection g (Γ u)) = β u
    rw [lambdaPunctured_deckReflection]
    apply Subtype.ext
    change conj (lambdaRatio (Γ u)) = (β u:ℂ)
    have hh : lambdaRatio (Γ u) = (α u:ℂ) := congrArg Subtype.val (congrFun (hp.liftPath_lifts α (e:ℍ) _) u)
    rw [hh,href]
  have hfirst : Δ 0 = (e:ℍ) := by
    change deckReflection g (Γ 0) = (e:ℍ)
    rw [show Γ 0 = e from hp.liftPath_zero ..]; exact hfix
  calc
    (hp.monodromy (.mk β) e:ℍ) = Δ 1 := hp.monodromy_eq_apply_one hproj hfirst
    _ = deckReflection g (hp.monodromy (.mk α) e:ℍ) := by
      rw [hp.coe_monodromy_mk]; rfl

open Path.Homotopic.Quotient in
/-- Crossing above zero through half of the actual peripheral loop changes
the real part of the lifted branch from one to zero. -/
theorem upper_half_endpoint_re {a b : ({0,1}ᶜ : Set ℂ)}
    (U L : Path a b) (e : lambdaPunctured ⁻¹' {a}) (he : (e:ℍ).re=1) (href : ∀ u, (L u:ℂ)=conj (U u:ℂ))
    (hloop : lambdaPunctured_isCoveringMap.monodromy (.mk (L.trans U.symm)) e =
      lambdaPunctured_quotientCovering.toPermFiber a zeroCuspDeck e) :
    (lambdaPunctured_isCoveringMap.monodromy (.mk U) e:ℍ).re=0 := by
  let hp := lambdaPunctured_isCoveringMap
  let hq := lambdaPunctured_quotientCovering
  have hfix : deckReflection zeroCuspDeck (e:ℍ) = e := by
    have h := (axisReflection_fixed_iff 1 (e:ℍ)).mpr (by simpa using he)
    simpa only [zpow_one,cuspPeriod_eq_zeroCuspDeck] using h
  have hR := reflected_path_endpoint U L e zeroCuspDeck hfix href
  have halg : (mk (L.trans U.symm)).trans (mk U) = mk L := by
    simp only [mk_trans,mk_symm,trans_assoc,symm_trans,trans_refl]
  have h : hp.monodromy (.mk L) e = hq.toPermFiber b zeroCuspDeck (hp.monodromy (.mk U) e) := by
    rw [← halg,hp.monodromy_trans_apply,hloop,hq.monodromy_toPermFiber]
  let w : ℍ := hp.monodromy (.mk U) e
  have hev : zeroCuspDeck • (J • w) = zeroCuspDeck • w := hR.symm.trans (congrArg Subtype.val h)
  have hw : J • w = w := MulAction.injective zeroCuspDeck hev
  have hw' := congrArg (fun y : ℍ ↦ (y:ℂ).re) hw
  simp only [UpperHalfPlane.coe_J_smul,Complex.neg_re,Complex.conj_re] at hw'
  change (w:ℂ).re=0; linarith

theorem positive_anchor {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) (hreal : RealSymmetricOnDisk f)
    (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')}) (he : (e:ℍ).re=1)
    (hA : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((sourceGammaZero ht ht').map (sourceMap hf).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e) :
    ∃ (a : sourceDisk t) (U : Path (sourceBasepoint ht ht') a), (a:ℂ)=((t/5:ℝ):ℂ) ∧ (∀ u, 0 ≤ (U u:ℂ).im) ∧
      (lambdaPunctured_isCoveringMap.monodromy (.mk (U.map (sourceMap hf).continuous)) e:ℍ).re=0 := by
  obtain ⟨a,U,L,ha,hU,href,h⟩ := source_zero_half_paths ht ht'
  let F := sourceMap hf
  refine ⟨a,U,ha,hU,upper_half_endpoint_re (U.map F.continuous) (L.map F.continuous) e he ?_ ?_⟩
  · intro u
    change f (L u:ℂ)=conj (f (U u:ℂ))
    rw [href,hreal _ (mem_ball_zero_iff.mpr (U u).property.1)]
  · have hm := Path.Homotopic.Quotient.eq.mpr (h.map F)
    rw [Path.map_trans,← Path.map_symm] at hm
    rw [hm]; exact hA

end BelgianChocolate.MarkedAxisTransport

namespace BelgianChocolate.MarkedAxisTransport
open Complex Set Metric Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate
open BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio
open BelgianChocolate.ModularLambdaReflection

theorem real_target_on_diameter {f : ℂ → ℂ} (hreal : RealSymmetricOnDisk f)
    {x : ℝ} (hx : |x| < 1) : (f (x:ℂ)).im=0 := by
  have h := hreal (x:ℂ) (mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx))
  rw [Complex.conj_ofReal] at h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi; linarith

private theorem cusp_zero_axis (τ : ℂ) (hr : τ.re=0) (hi : 0<τ.im) :
    ∃ r ∈ Ioo (-1:ℝ) 0, MarkedRealAxis.cusp (τ:ℂ)=(r:ℂ) := by

  have hnorm : Complex.normSq (τ:ℂ) = (τ:ℂ).im ^ 2 := by simp [Complex.normSq_apply, hr, pow_two]
  have he : -((Real.pi : ℂ) * Complex.I) / (τ:ℂ) = ((-(Real.pi / (τ:ℂ).im) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.div_re, hr, hnorm]
      field_simp
    · simp [Complex.div_im, hr, hnorm]
  refine ⟨-Real.exp (-(Real.pi / (τ:ℂ).im)), ⟨?_, neg_lt_zero.mpr (Real.exp_pos _)⟩, ?_⟩
  · have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos Real.pi_pos hi))
    linarith
  · simp [MarkedRealAxis.cusp, he, Complex.ofReal_exp]

/-- One common initial lift determines both axis markings. The positive
paths all share the upper half-circle continuation from the negative basepoint. -/
theorem source_axis_markings {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) (hreal : RealSymmetricOnDisk f)
    (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')}) (he : (e:ℍ).re=1)
    (hA : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((sourceGammaZero ht ht').map (sourceMap hf).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e) :
    (∀ x ∈ Ioo (-1:ℝ) 0, ∃ (a : sourceDisk t) (p : Path (sourceBasepoint ht ht') a),
      (a:ℂ)=(x:ℂ) ∧ (∀ u, (p u:ℂ).im=0) ∧
      let τ := (lambdaPunctured_isCoveringMap.monodromy (.mk (p.map (sourceMap hf).continuous)) e:ℍ)
      τ.re=1 ∧ MarkedRealAxis.cusp (τ:ℂ) ∈ MarkedRealAxis.curvedEdge) ∧
    (∃ (c : sourceDisk t) (U : Path (sourceBasepoint ht ht') c), (c:ℂ)=((t/5:ℝ):ℂ) ∧ (∀ u, 0 ≤ (U u:ℂ).im) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, ∃ (a : sourceDisk t) (p : Path c a), (a:ℂ)=(x:ℂ) ∧ (∀ u, (p u:ℂ).im=0) ∧
        let τ := (lambdaPunctured_isCoveringMap.monodromy
          (.mk ((U.trans p).map (sourceMap hf).continuous)) e:ℍ)
        τ.re=0 ∧ ∃ r ∈ Ioo (-1:ℝ) 0, MarkedRealAxis.cusp (τ:ℂ)=(r:ℂ)) := by
  constructor
  · exact negative_source_marking ht ht' hf (fun x hx ↦ real_target_on_diameter hreal
      (abs_lt.mpr ⟨hx.1,by linarith [hx.2]⟩)) e he
  · obtain ⟨c,U,hc,hU,hAnchor⟩ := positive_anchor ht ht' hf hreal e he hA
    refine ⟨c,U,hc,hU,?_⟩
    intro x hx
    have hI (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : (s:ℂ) ∈ sourceDisk t :=
      real_mem_sourceDisk ht (abs_lt.mpr ⟨by linarith [hs.1],hs.2⟩) hs.1.ne'
    have ht₅ : t/5 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith⟩
    let a : sourceDisk t := ⟨x,hI x hx⟩
    let p := realIntervalPath hI hc (a:=c) (b:=a) (y:=x) rfl ht₅ hx
    let F := sourceMap hf
    let hp := lambdaPunctured_isCoveringMap
    let e' := hp.monodromy (.mk (U.map F.continuous)) e
    have hα (u : unitInterval) : ((p.map F.continuous) u:ℂ).im=0 := by
      have hIu := (convex_Ioo (0:ℝ) 1).lineMap_mem ht₅ hx u.property
      exact real_target_on_diameter hreal (abs_lt.mpr ⟨by linarith [hIu.1],hIu.2⟩)
    have hh := liftPath_re_of_real (p.map F.continuous) hα e' 0 (by simpa [e',hp,F] using hAnchor) 1
    let τ : ℍ := hp.monodromy (.mk ((U.trans p).map F.continuous)) e
    have hτ : τ.re=0 := by
      dsimp only [τ]
      rw [Path.map_trans, FirstAnnulusTransport.transport_trans, hp.coe_monodromy_mk]; exact hh
    exact ⟨a,p,rfl,fun _ ↦ rfl,hτ,cusp_zero_axis (τ:ℂ) hτ τ.im_pos⟩

end BelgianChocolate.MarkedAxisTransport

namespace BelgianChocolate.MarkedAxisSlit
open Complex Set Metric Topology UpperHalfPlane
open scoped MatrixGroups
open BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio BelgianChocolate.MarkedAxisTransport

/-- Evaluation of a single based cusp lift agrees with modular transport
along any physical path contained in the closed upper half disk. -/
theorem eval_lift_on_upper_path {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')}) (Φ : C(Domain t,PuncturedUnitDisc))
    (hbase : Φ (basepoint ht ht') = markedCuspDisc e)
    (hΦ : cuspUPunctured ∘ Φ = (sourceMap hf) ∘ (inclusion ht))
    {a : sourceDisk t} (p : Path (sourceBasepoint ht ht') a)
    (hU : ∀ u, 0 ≤ (p u:ℂ).im) {v : Domain t} (hv : (v:ℂ)=(a:ℂ)) :
    Φ v = markedCuspDisc (lambdaPunctured_isCoveringMap.monodromy
      (.mk (p.map (sourceMap hf).continuous)) e) := by
  let p' : Path (basepoint ht ht') v := restrictPath p (fun u ↦ mem_of_im_nonneg _ (hU u)) rfl hv
  let α := p.map (sourceMap hf).continuous
  let hp := lambdaPunctured_isCoveringMap
  let Γ := hp.liftPath α (e:ℍ) (α.source.trans e.property.symm)
  have hp' (u : unitInterval) : inclusion ht (p' u) = p u := Subtype.ext rfl
  have hl : cuspUPunctured ∘ (Φ ∘ p') = cuspUPunctured ∘ (markedCuspDisc ∘ Γ) := by
    funext u
    change cuspUPunctured (Φ (p' u)) = cuspUPunctured (markedCuspDisc (Γ u))
    rw [cuspUPunctured_markedCuspDisc,show cuspUPunctured (Φ (p' u)) =
        sourceMap hf (inclusion ht (p' u)) from congrFun hΦ (p' u),hp']
    exact (congrFun (hp.liftPath_lifts α (e:ℍ) _) u).symm
  have h0 : Φ (p' 0) = markedCuspDisc (Γ 0) := by rw [p'.source,show Γ 0 = e from hp.liftPath_zero ..,hbase]
  have h := cuspUPunctured_isCoveringMap.eq_of_comp_eq (Φ.continuous.comp p'.continuous)
    (markedCuspDisc_continuous.comp Γ.continuous) hl 0 h0
  have he := congrFun h 1
  change Φ (p' 1) = markedCuspDisc (Γ 1) at he
  rw [p'.target] at he; exact he

/-- A single lift on the open slit neighborhood has the manuscript's two
boundary markings. Both follow from the same normalized lift at −1/2. -/
theorem lift_marked_real_axes {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) (hreal : RealSymmetricOnDisk f)
    (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')}) (he : (e:ℍ).re=1)
    (hA : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((sourceGammaZero ht ht').map (sourceMap hf).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ zeroCuspDeck e)
    (Φ : C(Domain t,PuncturedUnitDisc)) (hbase : Φ (basepoint ht ht') = markedCuspDisc e)
    (hΦ : cuspUPunctured ∘ Φ = (sourceMap hf) ∘ (inclusion ht)) :
    ∀ v : Domain t, (v:ℂ).im=0 → ((v:ℂ).re < 0 → (Φ v:ℂ) ∈ MarkedRealAxis.curvedEdge) ∧
      (0 < (v:ℂ).re → ∃ r ∈ Ioo (-1:ℝ) 0, (Φ v:ℂ)=(r:ℂ)) := by
  obtain ⟨hneg,c,U,_,hU,hpos⟩ := source_axis_markings ht ht' hf hreal e he hA
  intro v him
  have hr : |(v:ℂ).re|<1 := (v:ℂ).abs_re_le_norm.trans_lt v.property.1.1
  have hv : (v:ℂ)=((v:ℂ).re:ℂ) := Complex.ext rfl (by simpa using him)
  constructor
  · intro hneg'
    obtain ⟨a,p,ha,hp,_,hcurve⟩ := hneg (v:ℂ).re ⟨(abs_lt.mp hr).1,hneg'⟩
    have hh := eval_lift_on_upper_path ht ht' hf e Φ hbase hΦ p (fun u ↦ (hp u).ge) (hv.trans ha.symm)
    rw [hh]; exact hcurve
  · intro hpos'
    obtain ⟨a,p,ha,hp,_,haxis⟩ := hpos (v:ℂ).re ⟨hpos',(abs_lt.mp hr).2⟩
    have hpath := FirstAnnulusPaths.path_trans_property
      (P:=fun z : sourceDisk t ↦ 0 ≤ (z:ℂ).im) (p:=U) (q:=p) hU (fun u ↦ (hp u).ge)
    have hh := eval_lift_on_upper_path ht ht' hf e Φ hbase hΦ (U.trans p) hpath (hv.trans ha.symm)
    rw [hh]; exact haxis

end BelgianChocolate.MarkedAxisSlit

/-! A physical positive circle may start at any phase. A modular one-cusp deck
step along that circle supplies a based lift to the cusp cover on the half-disc. -/

namespace BelgianChocolate.UpperHalfDisk

open Complex Metric Set UpperHalfPlane
open scoped MatrixGroups
open BelgianChocolate.ModularLambdaRatio

/-- The known orientation of a concrete circle makes it a generator, even when
the source basepoint is the left foot instead of the right foot. -/
theorem circleMap_generates_of_starConvex {V : Set ℂ} {p : ℂ} {r : ℝ} (hstar : StarConvex ℝ p V) (hr : 0 < r)
    (hS : sphere p r ⊆ V) {a : ↥(V \ {p})} (γ : Path a a) (θ : ℝ) (hγ : ∀ u : unitInterval,
      (γ u : ℂ) = circleMap p r (θ + 2 * Real.pi * u)) :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤ := by
  have hi := (hstar.fundamentalGroup_map_directionFrom_bijective hr hS a).injective
  apply Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one hi
  let angle (u : unitInterval) : ℝ := θ + 2 * Real.pi * u
  apply Circle.degree_eq_of_sub_eq _ (θ := angle) (by unfold angle; fun_prop)
  · intro u
    apply Subtype.ext
    change (Circle.exp (angle u) : ℂ) = (p.directionFrom V (γ u) : ℂ)
    rw [Circle.coe_exp, Complex.coe_directionFrom_apply, hγ, circleMap, add_sub_cancel_left]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_exp_ofReal_mul_I, mul_one]
    apply (eq_div_iff (ofReal_ne_zero.mpr hr.ne')).2
    exact mul_comm _ _
  · simp [angle]

/-- Transporting a generating circle along a tail gives a generator at its initial point. -/
theorem tailedLoop_generates {A : Type*} [TopologicalSpace A] {b c : A} (tail : Path b c) (round : Path c c)
    (hgen : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk round)) = ⊤) :
    Subgroup.zpowers (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((tail.trans round).trans tail.symm))) = ⊤ := by
  let E := (FundamentalGroup.fundamentalGroupMulEquivOfPath tail).symm
  have hclass : E (FundamentalGroup.fromPath (.mk round)) =
        FundamentalGroup.fromPath (.mk ((tail.trans round).trans tail.symm)) := by
    dsimp only [E]
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := E.surjective x
  have hy : y ∈ Subgroup.zpowers (FundamentalGroup.fromPath (.mk round)) := by
    rw [hgen]; exact Subgroup.mem_top _
  obtain ⟨n, rfl⟩ := hy
  rw [map_zpow, hclass]; exact Subgroup.zpow_mem_zpowers _ _

/-- A B-labelled positive tailed circle gives a based cusp lift on an open star-convex domain. -/
theorem existsUnique_cuspULift_of_tailed_circleMap_oneCuspDeck {V : Set ℂ} {p : ℂ} {r : ℝ}
    (hstar : StarConvex ℝ p V) (hOpen : IsOpen V) (hr : 0 < r) (hS : sphere p r ⊆ V)
    (f : C(↥(V \ {p}), ({0,1}ᶜ : Set ℂ))) {b a : ↥(V \ {p})} (tail : Path b a) (round : Path a a) (θ : ℝ)
    (hγ : ∀ u : unitInterval, (round u : ℂ) = circleMap p r (θ + 2 * Real.pi * u))
    (e : lambdaPunctured ⁻¹' {f b}) (hdeck : (lambdaPunctured_isCoveringMap.monodromy
      (.mk (((tail.trans round).trans tail.symm).map f.continuous)) e : ℍ) = oneCuspDeck • (e : ℍ)) :
    ∃! F : C(↥(V \ {p}), PuncturedUnitDisc), F b = markedCuspDisc e ∧ cuspUPunctured ∘ F = f := by
  let _ := hstar.pathConnectedSpace_diff_singleton (by simp [Complex.rank_real_complex]) hr hS
  let _ : LocallyPathConnectedSpace ↥(V \ {p}) := (hOpen.sdiff isClosed_singleton).locallyPathConnectedSpace
  exact existsUnique_lift_of_generatingLoop_monodromy _
    (tailedLoop_generates tail round (circleMap_generates_of_starConvex hstar hr hS round θ hγ))
    cuspUPunctured_isCoveringMap f ((cuspUPunctured_markedCuspDisc e).trans e.2)
    (cuspU_monodromy_eq_self_of_oneCuspDeck (((tail.trans round).trans tail.symm).map f.continuous) e hdeck)

end BelgianChocolate.UpperHalfDisk

/-! Lifting the actual disk competitor on the common slit domain using its
verified one-cusp monodromy from the first annulus. -/

namespace BelgianChocolate.MarkedAxisSlit

open Complex Set UpperHalfPlane BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups

/-- Restriction of the actual competitor to the punctured slit domain. -/
noncomputable def slitSourceMap {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : MarkedCompetitor t f) : C(Domain t, ({0,1}ᶜ : Set ℂ)) :=
  (sourceMap hf).comp (inclusion ht)

/-- The canonical modular step around the upper puncture gives a unique cusp
lift on the slit domain, based at the marked projection of the same fibre point. -/
theorem existsUnique_cuspULift_of_sourceGammaPlus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) (e : lambdaPunctured ⁻¹' {sourceMap hf (sourceBasepoint ht ht')})
    (hplus : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((sourceGammaPlus ht ht').map (sourceMap hf).continuous)) e =
        lambdaPunctured_quotientCovering.toPermFiber _ oneCuspDeck e) :
    ∃! F : C(Domain t, PuncturedUnitDisc),
      F (basepoint ht ht') = markedCuspDisc e ∧ cuspUPunctured ∘ F = slitSourceMap ht hf := by
  obtain ⟨c, T, R, hR, hmap⟩ := plus_paths ht ht'
  let v : lambdaPunctured ⁻¹' {slitSourceMap ht hf (basepoint ht ht')} := e
  have hmaps : ((T.trans R).trans T.symm).map (slitSourceMap ht hf).continuous =
      (sourceGammaPlus ht ht').map (sourceMap hf).continuous := by
    rw [← hmap]
    ext u
    rfl
  have hdeck : (lambdaPunctured_isCoveringMap.monodromy
      (.mk (((T.trans R).trans T.symm).map (slitSourceMap ht hf).continuous)) v : ℍ) =
        oneCuspDeck • (v : ℍ) := by
    rw [hmaps]; exact congrArg Subtype.val hplus
  exact UpperHalfDisk.existsUnique_cuspULift_of_tailed_circleMap_oneCuspDeck
    (slit_star ht (by linarith)) isOpen_slit (by positivity) (sphere_subset ht ht')
    (slitSourceMap ht hf) T R Real.pi hR v hdeck

end BelgianChocolate.MarkedAxisSlit

/-! The marked cusp lift of the original disk competitor on one slit domain. -/

namespace BelgianChocolate.SourceDiskPaths

open Complex Metric Set BelgianChocolate.ModularLambdaRatio BelgianChocolate.MarkedAxisSlit

/-- The half-disk lift is holomorphic across every ordinary point of both
real intervals. The zero over it is simple, and both boundary markings
belong to this very same lift. -/
theorem exists_marked_competitor_lift {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    (hreal : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {d : ℝ} (hder : HasDerivAt f (d : ℂ) 0) (hd : 0 < d) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ slit ∧ (∀ z ∈ slit, ‖φ z‖ < 1) ∧ (∀ z ∈ slit, cuspU (φ z) = f z) ∧
      φ ((t : ℂ) * I) = 0 ∧ (∃ d', HasDerivAt φ d' ((t : ℂ) * I) ∧ d' ≠ 0) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 0, φ (x : ℂ) ∈ MarkedRealAxis.curvedEdge) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (-1 : ℝ) 0, φ (x : ℂ) = (y : ℂ)) := by
  obtain ⟨e, hre, hz, hp, _⟩ := BelgianChocolate.SecondAnnulus.r19_source_common_lift ht ht' hf hreal hder hd
  obtain ⟨F, ⟨hbase, hF⟩, _⟩ := existsUnique_cuspULift_of_sourceGammaPlus ht ht' hf e hp
  have hF' (z : Domain t) : (cuspUPunctured (F z) : ℂ) = f z := congrArg Subtype.val (congrFun hF z)
  have hlt : t < 1 := by linarith
  have hm := upper_subset_slit (UpperHalfDisk.puncture_mem ht hlt)
  obtain ⟨a, ha, hne⟩ := hf.plus_simple
  obtain ⟨φ, hφF, hdiff, hnorm, hU, hzero, hφder, hφne⟩ :=
    cuspLift_fill_continuous isOpen_slit ((slit_star ht hlt).isPathConnected hm).isConnected.isPreconnected hm
      (hf.holomorphic.mono fun _ hz ↦ mem_ball_zero_iff.mpr hz.1)
      F hF' hf.plus_value ha hne
  have hAxes := lift_marked_real_axes ht ht' hf hreal e hre hz F hbase hF
  have hr (x : ℝ) (hx : ‖(x : ℂ)‖ < 1) (hx₀ : x ≠ 0) : (x : ℂ) ∈ slit \ {UpperHalfDisk.puncture t} := by
    refine ⟨⟨hx, Or.inl (by simpa using hx₀)⟩, ?_⟩
    intro he
    have him := congrArg Complex.im he
    simp [UpperHalfDisk.puncture] at him; linarith
  refine ⟨φ, hdiff, hnorm, hU, hzero, ⟨_, hφder, hφne⟩, ?_, ?_⟩
  · intro x hx
    have hn : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_neg hx.2] using neg_lt.mpr hx.1
    let v : Domain t := ⟨(x : ℂ), hr x hn hx.2.ne⟩
    rw [hφF v]; exact (hAxes v (by simp [v])).1 (by simpa [v] using hx.2)
  · intro x hx
    have hn : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
    let v : Domain t := ⟨(x : ℂ), hr x hn hx.1.ne'⟩
    rw [hφF v]; exact (hAxes v (by simp [v])).2 (by simpa [v] using hx.1)

end BelgianChocolate.SourceDiskPaths
