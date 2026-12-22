import Goldberg.Shared.FirstAnnulusPaths
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Star

namespace BelgianChocolate.SourceDiskPaths

open Complex Metric Set unitInterval
open BelgianChocolate.FirstAnnulusPaths (cutDomain base foot scale)

/-- The full scaled disk retains all three punctures. -/
def scaledDisk (t : ℝ) : Set ℂ := {s | ‖s‖ < 1 / t ∧ s ≠ 0 ∧ s ≠ -1 ∧ s ≠ 1}

/-- The physical source disk, with the three prescribed preimages removed. -/
def sourceDisk (t : ℝ) : Set ℂ := {z | ‖z‖ < 1 ∧ z ≠ 0 ∧ z ≠ (t : ℂ) * Complex.I ∧ z ≠ -(t : ℂ) * Complex.I}

theorem cut_subset_scaledDisk (t : ℝ) : cutDomain t ⊆ scaledDisk t := by
  rintro s ⟨hn, hcut, hzero, hneg⟩
  refine ⟨hn, hzero, hneg, ?_⟩
  intro h
  subst s
  exact hcut ⟨by simp, by simp, by simpa using hn⟩

noncomputable def cutInclusion (t : ℝ) : C(cutDomain t, scaledDisk t) :=
  ⟨fun s => ⟨s, cut_subset_scaledDisk t s.property⟩, Continuous.subtype_mk continuous_subtype_val _⟩

noncomputable def scaledBasepoint {t : ℝ} (ht : 0 < t) (_ht' : t ≤ 1 / 10) : scaledDisk t :=
  cutInclusion t (FirstAnnulusPaths.basepoint ht)

noncomputable def scaledGammaZero {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (scaledBasepoint ht ht') (scaledBasepoint ht ht') :=
  (FirstAnnulusPaths.gammaZero ht ht').map (cutInclusion t).continuous

noncomputable def scaledGammaPlus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (scaledBasepoint ht ht') (scaledBasepoint ht ht') :=
  (FirstAnnulusPaths.gammaPlus ht ht').map (cutInclusion t).continuous

theorem scaled_pairWord {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    (FirstAnnulusPaths.pairWord ht ht').map (cutInclusion t).continuous =
      (scaledGammaZero ht ht').trans (scaledGammaPlus ht ht') := by
  exact Path.map_trans _ _ _

theorem mem_scaledDisk_of_im_ne_zero {t : ℝ} {s : ℂ} (hn : ‖s‖ < 1 / t)
    (hi : s.im ≠ 0) : s ∈ scaledDisk t := by
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro h; exact hi (by rw [h, Complex.zero_im])
  · intro h; exact hi (by rw [h, Complex.neg_im, Complex.one_im, neg_zero])
  · intro h; exact hi (by rw [h, Complex.one_im])

private theorem radius_ge_ten {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    10 ≤ 1 / t := (le_div_iff₀ ht).2 (by linarith)

private theorem base_im {t : ℝ} (ht : 0 < t) : (base t).im < 0 := by
  have hp : 0 < 1 / (2 * t) := one_div_pos.mpr (by positivity)
  simpa [base, Complex.mul_im] using (neg_lt_zero.mpr hp)

private theorem foot_one_im : (foot 1).im < 0 := by norm_num [foot, Complex.mul_im]

private theorem foot_one_norm : ‖foot 1‖ ≤ 6 / 5 := by
  have h := norm_sub_le (1 : ℂ) (((1 / 5 : ℝ) : ℂ) * Complex.I)
  norm_num [foot, norm_mul, norm_div] at h ⊢; exact h

theorem foot_one_mem {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) : foot 1 ∈ scaledDisk t :=
  mem_scaledDisk_of_im_ne_zero (by linarith [foot_one_norm, radius_ge_ten ht ht']) foot_one_im.ne

theorem minus_tail_mem {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) (u : I) :
    AffineMap.lineMap (base t) (foot 1) (u : ℝ) ∈ scaledDisk t ∧
      (AffineMap.lineMap (base t) (foot 1) (u : ℝ)).im < 0 := by
  have hn : AffineMap.lineMap (base t) (foot 1) (u : ℝ) ∈ ball (0 : ℂ) (1 / t) :=
    (convex_ball _ _).lineMap_mem (mem_ball_zero_iff.mpr (FirstAnnulusPaths.base_mem ht).1)
      (mem_ball_zero_iff.mpr (foot_one_mem ht ht').1) u.property
  have hi : (AffineMap.lineMap (base t) (foot 1) (u : ℝ)).im < 0 := by
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have h₀ := mul_nonpos_of_nonneg_of_nonpos u.property.1 foot_one_im.le
    rcases eq_or_lt_of_le u.property.2 with he | he
    · rw [he]
      simpa using foot_one_im
    · have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr he) (base_im ht)
      linarith
  exact ⟨mem_scaledDisk_of_im_ne_zero (mem_ball_zero_iff.mp hn) hi.ne, hi⟩

/-- All three marked circles, including their smaller concentric circles, stay in the full punctured disk. -/
theorem scaled_circle_mem {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p s : ℂ} (hp : p = 0 ∨ p = -1 ∨ p = 1) (hr : 0 < r) (hr' : r ≤ 1 / 5)
    (hs : s ∈ sphere p r) : s ∈ scaledDisk t := by
  have hd : ‖s - p‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hs
  have hnp : ‖p‖ ≤ 1 := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hnorm : ‖s‖ ≤ 6 / 5 := by
    have hb := norm_add_le (s - p) p
    rw [sub_add_cancel, hd] at hb; linarith
  refine ⟨by linarith [radius_ge_ten ht ht'], ?_, ?_, ?_⟩
  · intro h
    rw [h] at hd
    rcases hp with rfl | rfl | rfl <;> norm_num at hd <;> linarith
  · intro h
    rw [h] at hd
    rcases hp with rfl | rfl | rfl <;> norm_num at hd <;> linarith
  · intro h
    rw [h] at hd
    rcases hp with rfl | rfl | rfl <;> norm_num at hd <;> linarith

noncomputable def minusFootpoint {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) : scaledDisk t :=
  ⟨foot 1, foot_one_mem ht ht'⟩

noncomputable def minusTail {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (scaledBasepoint ht ht') (minusFootpoint ht ht') where
  toFun u := ⟨AffineMap.lineMap (base t) (foot 1) (u : ℝ), (minus_tail_mem ht ht' u).1⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by apply Subtype.ext; simp [scaledBasepoint, cutInclusion, FirstAnnulusPaths.basepoint]
  target' := by apply Subtype.ext; simp [minusFootpoint]

noncomputable def minusRound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (minusFootpoint ht ht') (minusFootpoint ht ht') where
  toFun u := ⟨circleMap 1 (1 / 5) (-(Real.pi / 2) + 2 * Real.pi * (u : ℝ)),
    scaled_circle_mem ht ht' (Or.inr (Or.inr rfl)) (by norm_num) le_rfl
      (circleMap_mem_sphere 1 (by norm_num) _)⟩
  continuous_toFun := Continuous.subtype_mk (by unfold circleMap; fun_prop) _
  source' := by
    apply Subtype.ext
    change circleMap 1 (1 / 5) (-(Real.pi / 2) + 2 * Real.pi * 0) = foot 1
    rw [mul_zero, add_zero, ← neg_div, circleMap_neg_pi_div_two]; rfl
  target' := by
    apply Subtype.ext
    change circleMap 1 (1 / 5) (-(Real.pi / 2) + 2 * Real.pi * 1) = foot 1
    rw [mul_one, periodic_circleMap, ← neg_div, circleMap_neg_pi_div_two]; rfl

noncomputable def scaledGammaMinus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (scaledBasepoint ht ht') (scaledBasepoint ht ht') :=
  ((minusTail ht ht').trans (minusRound ht ht')).trans (minusTail ht ht').symm

/-- The three positively oriented marked loops in manuscript execution order. -/
noncomputable def scaledTripleWord {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (scaledBasepoint ht ht') (scaledBasepoint ht ht') :=
  ((scaledGammaMinus ht ht').trans (scaledGammaZero ht ht')).trans (scaledGammaPlus ht ht')

/-- Inverse to the scaled coordinate (s=iz/t). -/
noncomputable def unscale (t : ℝ) (s : ℂ) : ℂ := -(t : ℂ) * Complex.I * s

theorem scale_eq_mul (t : ℝ) (z : ℂ) : scale t z = (Complex.I / (t : ℂ)) * z := by
  unfold scale; ring

theorem unscale_eq_mul (t : ℝ) (s : ℂ) : unscale t s = (-(t : ℂ) * Complex.I) * s := rfl

theorem scale_unscale {t : ℝ} (ht : 0 < t) (s : ℂ) : scale t (unscale t s) = s := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold scale unscale
  rw [show Complex.I * (-(t : ℂ) * Complex.I * s) =
    -((t : ℂ) * s) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
  field_simp

theorem unscale_scale {t : ℝ} (ht : 0 < t) (z : ℂ) : unscale t (scale t z) = z := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [scale_eq_mul, unscale_eq_mul]
  calc
    _ = -((t : ℂ) * z) * (Complex.I * Complex.I) / (t : ℂ) := by ring
    _ = z := by rw [Complex.I_mul_I]; field_simp

@[simp] theorem scale_zero (t : ℝ) : scale t 0 = 0 := by simp [scale]

theorem scale_lower {t : ℝ} (ht : 0 < t) : scale t (-(t : ℂ) * Complex.I) = 1 := by
  rw [neg_mul, scale_eq_mul, mul_neg, ← scale_eq_mul, FirstAnnulusPaths.scale_upper ht, neg_neg]

theorem norm_scale {t : ℝ} (ht : 0 < t) (z : ℂ) : ‖scale t z‖ = ‖z‖ / t := by simp [scale, abs_of_pos ht]

theorem norm_unscale {t : ℝ} (ht : 0 < t) (s : ℂ) : ‖unscale t s‖ = t * ‖s‖ := by simp [unscale, abs_of_pos ht]

theorem scale_mapsTo {t : ℝ} (ht : 0 < t) : MapsTo (scale t) (sourceDisk t) (scaledDisk t) := by
  rintro z ⟨hn, h0, hU, hL⟩
  have hi : Function.Injective (scale t) := Function.LeftInverse.injective (unscale_scale ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_scale ht]
    exact div_lt_div_of_pos_right hn ht
  · rw [← scale_zero t]; exact fun h => h0 (hi h)
  · rw [← FirstAnnulusPaths.scale_upper ht]; exact fun h => hU (hi h)
  · rw [← scale_lower ht]; exact fun h => hL (hi h)

theorem unscale_mapsTo {t : ℝ} (ht : 0 < t) : MapsTo (unscale t) (scaledDisk t) (sourceDisk t) := by
  rintro s ⟨hn, h0, hU, hL⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_unscale ht, mul_comm]
    exact (lt_div_iff₀ ht).mp hn
  · intro h
    have hs := congrArg (scale t) h
    rw [scale_unscale ht, scale_zero] at hs; exact h0 hs
  · intro h
    have hs := congrArg (scale t) h
    rw [scale_unscale ht, FirstAnnulusPaths.scale_upper ht] at hs; exact hU hs
  · intro h
    have hs := congrArg (scale t) h
    rw [scale_unscale ht, scale_lower ht] at hs; exact hL hs

noncomputable def scaleHomeomorph {t : ℝ} (ht : 0 < t) : sourceDisk t ≃ₜ scaledDisk t where
  toFun z := ⟨scale t z, scale_mapsTo ht z.property⟩
  invFun s := ⟨unscale t s, unscale_mapsTo ht s.property⟩
  left_inv z := Subtype.ext (unscale_scale ht z)
  right_inv s := Subtype.ext (scale_unscale ht s)
  continuous_toFun := Continuous.subtype_mk (by unfold scale; fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by unfold unscale; fun_prop) _

noncomputable def sourceBasepoint {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) : sourceDisk t :=
  (scaleHomeomorph ht).symm (scaledBasepoint ht ht')

theorem sourceBasepoint_coe {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    (sourceBasepoint ht ht' : ℂ) = -1 / 2 := by
  change unscale t (base t) = -1 / 2
  rw [← FirstAnnulusPaths.scale_base t, unscale_scale ht]

noncomputable def sourceGammaZero {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (sourceBasepoint ht ht') (sourceBasepoint ht ht') :=
  (scaledGammaZero ht ht').map (scaleHomeomorph ht).symm.continuous

noncomputable def sourceGammaPlus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (sourceBasepoint ht ht') (sourceBasepoint ht ht') :=
  (scaledGammaPlus ht ht').map (scaleHomeomorph ht).symm.continuous

noncomputable def sourceGammaMinus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    Path (sourceBasepoint ht ht') (sourceBasepoint ht ht') :=
  (scaledGammaMinus ht ht').map (scaleHomeomorph ht).symm.continuous

theorem unscale_lineMap {t : ℝ} (ht : 0 < t) (a b : ℂ) (u : ℝ) : unscale t (AffineMap.lineMap a b u) =
      AffineMap.lineMap (unscale t a) (unscale t b) u := by
  apply Function.LeftInverse.injective (unscale_scale ht)
  rw [scale_unscale ht, FirstAnnulusPaths.scale_lineMap, scale_unscale ht, scale_unscale ht]

theorem unscale_foot {t : ℝ} (ht : 0 < t) (p : ℂ) : unscale t (foot p) = unscale t p - ((t / 5 : ℝ) : ℂ) := by
  apply Function.LeftInverse.injective (unscale_scale ht)
  rw [scale_unscale ht, FirstAnnulusPaths.scale_foot ht, scale_unscale ht]

theorem unscale_circleMap {t : ℝ} (ht : 0 < t) (p : ℂ) (θ : ℝ) :
    unscale t (circleMap p (1 / 5) (-(Real.pi / 2) + θ)) = circleMap (unscale t p) (t / 5) (Real.pi + θ) := by
  apply Function.LeftInverse.injective (unscale_scale ht)
  rw [scale_unscale ht, FirstAnnulusPaths.scale_circleMap ht, scale_unscale ht]

@[simp] theorem unscale_zero (t : ℝ) : unscale t 0 = 0 := by simp [unscale]

theorem unscale_neg_one {t : ℝ} (ht : 0 < t) : unscale t (-1) = (t : ℂ) * Complex.I := by
  rw [← FirstAnnulusPaths.scale_upper ht, unscale_scale ht]

theorem unscale_one {t : ℝ} (ht : 0 < t) : unscale t 1 = -(t : ℂ) * Complex.I := by
  rw [← scale_lower ht, unscale_scale ht]

/-- A source loop is made of the prescribed straight tail, a full positive turn,
and the reversed tail. The formula is given in the original (z)-coordinate. -/
def IsDirectedSourceLoop {t : ℝ} {b : sourceDisk t} (p : ℂ) (γ : Path b b) : Prop :=
  ∃ (c : sourceDisk t) (tail : Path b c) (round : Path c c),
    (∀ u : I, (tail u : ℂ) = AffineMap.lineMap (-1 / 2 : ℂ) (p - ((t / 5 : ℝ) : ℂ)) (u : ℝ)) ∧
    (∀ u : I, (round u : ℂ) = circleMap p (t / 5) (Real.pi + 2 * Real.pi * (u : ℝ))) ∧
    γ = (tail.trans round).trans tail.symm

private theorem directedSourceLoop_of_scaled {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} {c : scaledDisk t} (tail : Path (scaledBasepoint ht ht') c) (round : Path c c)
    (htail : ∀ u : I, (tail u : ℂ) = AffineMap.lineMap (base t) (foot p) (u : ℝ))
    (hround : ∀ u : I, (round u : ℂ) = circleMap p (1 / 5) (-(Real.pi / 2) + 2 * Real.pi * (u : ℝ))) :
    IsDirectedSourceLoop (unscale t p)
      (((tail.trans round).trans tail.symm).map (scaleHomeomorph ht).symm.continuous) := by
  let H := (scaleHomeomorph ht).symm
  refine ⟨H c, tail.map H.continuous, round.map H.continuous, ?_, ?_, ?_⟩
  · intro u
    change unscale t (tail u : ℂ) = _
    rw [htail, unscale_lineMap ht, unscale_foot ht, ← FirstAnnulusPaths.scale_base t, unscale_scale ht]
  · intro u
    change unscale t (round u : ℂ) = _
    rw [hround, unscale_circleMap ht]
  · rw [Path.map_trans, Path.map_trans, Path.map_symm]

private theorem directedSourceLoop_of_cut {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} (hp : p = 0 ∨ p = -1) :
    IsDirectedSourceLoop (unscale t p)
      (((FirstAnnulusPaths.tailedCircle ht ht' hp).map (cutInclusion t).continuous).map
        (scaleHomeomorph ht).symm.continuous) := by
  let T := (FirstAnnulusPaths.tail ht ht' hp).map (cutInclusion t).continuous
  let R := (FirstAnnulusPaths.round ht ht' hp).map (cutInclusion t).continuous
  have hmap : (FirstAnnulusPaths.tailedCircle ht ht' hp).map (cutInclusion t).continuous =
      (T.trans R).trans T.symm := by
    simp only [FirstAnnulusPaths.tailedCircle, Path.map_trans, ← Path.map_symm, T, R]
  rw [hmap]
  exact directedSourceLoop_of_scaled ht ht' (p := p) T R (fun _ => rfl) (fun _ => rfl)

theorem sourceGammaZero_directed {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    IsDirectedSourceLoop 0 (sourceGammaZero ht ht') := by
  have h := directedSourceLoop_of_cut ht ht' (p := 0) (Or.inl rfl)
  rw [unscale_zero] at h; exact h

theorem sourceGammaPlus_directed {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    IsDirectedSourceLoop ((t : ℂ) * Complex.I) (sourceGammaPlus ht ht') := by
  have h := directedSourceLoop_of_cut ht ht' (p := -1) (Or.inr rfl)
  rw [unscale_neg_one ht] at h; exact h

theorem sourceGammaMinus_directed {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    IsDirectedSourceLoop (-(t : ℂ) * Complex.I) (sourceGammaMinus ht ht') := by
  have h := directedSourceLoop_of_scaled ht ht' (p := 1) (minusTail ht ht') (minusRound ht ht')
    (fun _ => rfl) (fun _ => rfl)
  rw [unscale_one ht] at h; exact h

end BelgianChocolate.SourceDiskPaths

/-! Normalize a single source competitor for use in both annulus arguments. -/

namespace BelgianChocolate.SourceDiskPaths

open Complex Metric Set Topology
open BelgianChocolate.FirstAnnulusPaths (cutDomain)

/-- The holomorphic disk competitor with the three prescribed simple
preimages. It defines a map to the twice-punctured plane on the source disk. -/
structure MarkedCompetitor (t : ℝ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f (ball 0 1)
  avoids : MapsTo f (sourceDisk t) ({0, 1}ᶜ : Set ℂ)
  zero_value : f 0 = 0
  plus_value : f ((t : ℂ) * Complex.I) = 1
  minus_value : f (-(t : ℂ) * Complex.I) = 1
  zero_simple : ∃ d, HasDerivAt f d 0 ∧ d ≠ 0
  plus_simple : ∃ d, HasDerivAt f d ((t : ℂ) * Complex.I) ∧ d ≠ 0
  minus_simple : ∃ d, HasDerivAt f d (-(t : ℂ) * Complex.I) ∧ d ≠ 0

noncomputable def normalized (t : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := f ∘ unscale t

theorem unscale_hasDerivAt (t : ℝ) (s : ℂ) : HasDerivAt (unscale t) (-(t : ℂ) * Complex.I) s := by
  unfold unscale
  simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-(t : ℂ) * Complex.I)

theorem normalized_hasDerivAt {t : ℝ} {f : ℂ → ℂ} {s d : ℂ} (h : HasDerivAt f d (unscale t s)) :
    HasDerivAt (normalized t f) (d * (-(t : ℂ) * Complex.I)) s :=
  HasDerivAt.comp s h (unscale_hasDerivAt t s)

theorem normalized_hasDerivAt_ne_zero {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} {s : ℂ}
    (h : ∃ d, HasDerivAt f d (unscale t s) ∧ d ≠ 0) :
    ∃ d, HasDerivAt (normalized t f) d s ∧ d ≠ 0 := by
  obtain ⟨d, hd, hne⟩ := h
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact ⟨_, normalized_hasDerivAt hd, mul_ne_zero hne (mul_ne_zero (neg_ne_zero.mpr htc) Complex.I_ne_zero)⟩

theorem normalized_mapsTo {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    MapsTo (normalized t f) (scaledDisk t) ({0, 1}ᶜ : Set ℂ) :=
  hf.avoids.comp (unscale_mapsTo ht)

theorem normalized_cut_mapsTo {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    MapsTo (normalized t f) (cutDomain t) ({0, 1}ᶜ : Set ℂ) :=
  (normalized_mapsTo ht hf).mono (cut_subset_scaledDisk t) Subset.rfl

theorem normalized_differentiableOn {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    DifferentiableOn ℂ (normalized t f) (ball 0 (1 / t)) := by
  refine hf.holomorphic.comp (fun s _ => (unscale_hasDerivAt t s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  apply mem_ball_zero_iff.mpr
  rw [norm_unscale ht, mul_comm]; exact (lt_div_iff₀ ht).mp (mem_ball_zero_iff.mp hs)

theorem normalized_cut_differentiableOn {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : MarkedCompetitor t f) : DifferentiableOn ℂ (normalized t f) (cutDomain t) :=
  (normalized_differentiableOn ht hf).mono (fun _ hs => mem_ball_zero_iff.mpr hs.1)

theorem normalized_values {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    normalized t f 0 = 0 ∧ normalized t f (-1) = 1 ∧ normalized t f 1 = 1 := by
  exact ⟨by simpa [normalized] using hf.zero_value,
    by simpa [normalized, unscale_neg_one ht] using hf.plus_value,
    by simpa [normalized, unscale_one ht] using hf.minus_value⟩

theorem normalized_simple {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : MarkedCompetitor t f)
    {p : ℂ} (hp : p = 0 ∨ p = -1 ∨ p = 1) :
    ∃ d, HasDerivAt (normalized t f) d p ∧ d ≠ 0 := by
  apply normalized_hasDerivAt_ne_zero ht
  rcases hp with rfl | rfl | rfl
  · simpa using hf.zero_simple
  · simpa only [unscale_neg_one ht] using hf.plus_simple
  · simpa only [unscale_one ht] using hf.minus_simple

theorem normalized_continuousOn_marked_ball {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) {p : ℂ} (hp : p = 0 ∨ p = -1 ∨ p = 1) :
    ContinuousOn (normalized t f) (ball p 1) := by
  apply (normalized_differentiableOn ht hf).continuousOn.mono
  intro s hs
  have hsp : ‖s - p‖ < 1 := by simpa [Complex.dist_eq] using hs
  have hR : 10 ≤ 1 / t := (le_div_iff₀ ht).2 (by linarith)
  have hnp : ‖p‖ ≤ 1 := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hn := norm_add_le (s - p) p
  rw [sub_add_cancel] at hn; exact mem_ball_zero_iff.mpr (by linarith)

noncomputable def sourceMap {t : ℝ} {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    C(sourceDisk t, ({0, 1}ᶜ : Set ℂ)) where
  toFun z := ⟨f z, hf.avoids z.property⟩
  continuous_toFun := by
    have hsub : sourceDisk t ⊆ ball (0 : ℂ) 1 := fun _ hz => mem_ball_zero_iff.mpr hz.1
    exact (hf.holomorphic.continuousOn.mono hsub).domRestrict.subtype_mk _

noncomputable def normalizedMap {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : MarkedCompetitor t f) : C(scaledDisk t, ({0, 1}ᶜ : Set ℂ)) :=
  (sourceMap hf).comp ⟨(scaleHomeomorph ht).symm, (scaleHomeomorph ht).symm.continuous⟩

noncomputable def normalizedCutMap {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : MarkedCompetitor t f) : C(cutDomain t, ({0, 1}ᶜ : Set ℂ)) :=
  (normalizedMap ht hf).comp (cutInclusion t)

theorem normalized_image_zero_cut {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    (scaledGammaZero ht ht').map (normalizedMap ht hf).continuous =
      (FirstAnnulusPaths.gammaZero ht ht').map (normalizedCutMap ht hf).continuous := by
  ext u
  rfl

theorem normalized_image_plus_cut {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    (scaledGammaPlus ht ht').map (normalizedMap ht hf).continuous =
      (FirstAnnulusPaths.gammaPlus ht ht').map (normalizedCutMap ht hf).continuous := by
  ext u
  rfl

theorem source_image_zero_eq_normalized {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    (sourceGammaZero ht ht').map (sourceMap hf).continuous =
      (scaledGammaZero ht ht').map (normalizedMap ht hf).continuous := by
  ext u
  rfl

theorem source_image_plus_eq_normalized {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    (sourceGammaPlus ht ht').map (sourceMap hf).continuous =
      (scaledGammaPlus ht ht').map (normalizedMap ht hf).continuous := by
  ext u
  rfl

theorem source_image_minus_eq_normalized {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    (sourceGammaMinus ht ht').map (sourceMap hf).continuous =
      (scaledGammaMinus ht ht').map (normalizedMap ht hf).continuous := by
  ext u
  rfl

end BelgianChocolate.SourceDiskPaths

/-! Normalize the real source coordinate so that the simple derivative at zero is positive. -/

namespace BelgianChocolate.SourceDiskPaths

open Complex Metric Set Filter
open scoped ComplexConjugate Topology

/-- The manuscript's conjugation condition on the unscaled unit disk. -/
def RealSymmetricOnDisk (f : ℂ → ℂ) : Prop := ∀ z ∈ ball (0 : ℂ) 1, f (conj z) = conj (f z)

theorem source_deriv_zero_real {f : ℂ → ℂ} {d : ℂ} (hreal : RealSymmetricOnDisk f)
    (hd : HasDerivAt f d 0) : d.im = 0 := by
  have hconj : HasDerivAt (conj ∘ f ∘ conj) (conj d) 0 := by simpa only [map_zero] using hd.conj_conj
  have heq : f =ᶠ[𝓝 (0 : ℂ)] (conj ∘ f ∘ conj) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    change f z = conj (f (conj z))
    rw [hreal z hz, conj_conj]
  have h := congrArg Complex.im ((hconj.congr_of_eventuallyEq heq).unique hd)
  rw [Complex.conj_im] at h; linarith

theorem neg_mapsTo_sourceDisk (t : ℝ) : MapsTo (fun z : ℂ => -z) (sourceDisk t) (sourceDisk t) := by
  rintro z ⟨hn, hzero, hplus, hminus⟩
  refine ⟨by simpa only [norm_neg] using hn, neg_ne_zero.mpr hzero, ?_, ?_⟩
  · intro h
    apply hminus
    simpa only [neg_neg, neg_mul] using congrArg Neg.neg h
  · intro h
    apply hplus
    simpa only [neg_neg, neg_mul] using congrArg Neg.neg h

private theorem hasDerivAt_sourceNeg (z : ℂ) : HasDerivAt (fun w : ℂ => -w) (-1) z := by
  simpa only [id_eq, neg_one_mul] using (hasDerivAt_id z).const_mul (-1 : ℂ)

theorem hasDerivAt_neg_source {f : ℂ → ℂ} {d z : ℂ} (hd : HasDerivAt f d (-z)) :
    HasDerivAt (fun w => f (-w)) (-d) z := by
  simpa only [Function.comp_def, mul_neg, mul_one] using
    HasDerivAt.comp z hd (hasDerivAt_sourceNeg z)

theorem markedCompetitor_neg_source {t : ℝ} {f : ℂ → ℂ} (hf : MarkedCompetitor t f) :
    MarkedCompetitor t (fun z => f (-z)) where
  holomorphic := by
    refine hf.holomorphic.comp (fun z _ =>
      (hasDerivAt_sourceNeg z).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    exact mem_ball_zero_iff.mpr (by simpa only [norm_neg] using mem_ball_zero_iff.mp hz)
  avoids := hf.avoids.comp (neg_mapsTo_sourceDisk t)
  zero_value := by simpa only [neg_zero] using hf.zero_value
  plus_value := by simpa only [neg_mul] using hf.minus_value
  minus_value := by simpa only [neg_mul, neg_neg] using hf.plus_value
  zero_simple := by
    obtain ⟨d, hd, hne⟩ := hf.zero_simple
    exact ⟨-d, hasDerivAt_neg_source (by simpa only [neg_zero] using hd), neg_ne_zero.mpr hne⟩
  plus_simple := by
    obtain ⟨d, hd, hne⟩ := hf.minus_simple
    exact ⟨-d, hasDerivAt_neg_source (by simpa only [neg_mul] using hd), neg_ne_zero.mpr hne⟩
  minus_simple := by
    obtain ⟨d, hd, hne⟩ := hf.plus_simple
    exact ⟨-d, hasDerivAt_neg_source (by simpa only [neg_mul, neg_neg] using hd), neg_ne_zero.mpr hne⟩

theorem realSymmetric_neg_source {f : ℂ → ℂ} (hreal : RealSymmetricOnDisk f) :
    RealSymmetricOnDisk (fun z => f (-z)) := by
  intro z hz
  have hnz : -z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (by simpa only [norm_neg] using mem_ball_zero_iff.mp hz)
  simpa only [map_neg] using hreal (-z) hnz

/-- Reversing the source coordinate if necessary supplies the positive
derivative convention and preserves the original real-symmetric competitor class. -/
theorem exists_positive_source_derivative {t : ℝ} {f : ℂ → ℂ}
    (hf : MarkedCompetitor t f) (hreal : RealSymmetricOnDisk f) :
    ∃ (g : ℂ → ℂ) (d : ℂ), (g = f ∨ g = fun z => f (-z)) ∧ MarkedCompetitor t g ∧ RealSymmetricOnDisk g ∧
        HasDerivAt g d 0 ∧ d.im = 0 ∧ 0 < d.re := by
  obtain ⟨d, hd, hne⟩ := hf.zero_simple
  have him := source_deriv_zero_real hreal hd
  have hre : d.re ≠ 0 := by
    intro hr
    exact hne (Complex.ext (hr.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm))
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · have hd' : HasDerivAt (fun z => f (-z)) (-d) 0 :=
      hasDerivAt_neg_source (by simpa only [neg_zero] using hd)
    exact ⟨_, -d, Or.inr rfl, markedCompetitor_neg_source hf, realSymmetric_neg_source hreal, hd',
      by rw [Complex.neg_im, him, neg_zero], by rw [Complex.neg_re]; exact neg_pos.mpr hneg⟩
  · exact ⟨f, d, Or.inl rfl, hf, hreal, hd, him, hpos⟩

end BelgianChocolate.SourceDiskPaths

/-! Real reflection on the full source disk reverses the actual positive loops. -/

namespace BelgianChocolate.SourceDiskPaths

open Complex Metric Set unitInterval
open scoped ComplexConjugate

private theorem conj_neg_half : conj (-1 / 2 : ℂ) = -1 / 2 := by
  have h : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [map_div₀, map_neg, map_one, h]

private theorem conj_upper (t : ℝ) : conj ((t : ℂ) * Complex.I) = -(t : ℂ) * Complex.I := by
  simp [mul_neg, neg_mul]

private theorem conj_lower (t : ℝ) : conj (-(t : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
  simp [mul_neg, neg_mul]

theorem conj_mapsTo_sourceDisk (t : ℝ) : MapsTo (conj : ℂ → ℂ) (sourceDisk t) (sourceDisk t) := by
  rintro z ⟨hn, h₀, h₁, h₂⟩
  refine ⟨by simpa only [norm_conj] using hn, ?_, ?_, ?_⟩
  · intro h
    have hh := congrArg conj h
    rw [conj_conj, map_zero] at hh; exact h₀ hh
  · intro h
    have hh := congrArg conj h
    rw [conj_conj, conj_upper] at hh; exact h₂ hh
  · intro h
    have hh := congrArg conj h
    rw [conj_conj, conj_lower] at hh; exact h₁ hh

noncomputable def sourceReflection (t : ℝ) : sourceDisk t ≃ₜ sourceDisk t where
  toFun z := ⟨conj z, conj_mapsTo_sourceDisk t z.property⟩
  invFun z := ⟨conj z, conj_mapsTo_sourceDisk t z.property⟩
  left_inv z := Subtype.ext (conj_conj (z : ℂ))
  right_inv z := Subtype.ext (conj_conj (z : ℂ))
  continuous_toFun := Continuous.subtype_mk (continuous_conj.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_conj.comp continuous_subtype_val) _

theorem sourceReflection_apply {t : ℝ} (z : sourceDisk t) : (sourceReflection t z : ℂ) = conj (z : ℂ) := rfl

theorem sourceReflection_base {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    sourceBasepoint ht ht' = sourceReflection t (sourceBasepoint ht ht') := by
  apply Subtype.ext
  rw [sourceReflection_apply, sourceBasepoint_coe, conj_neg_half]

/-- Reflect a source loop without changing its declared basepoint. -/
noncomputable def reflectSourceLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    (γ : Path (sourceBasepoint ht ht') (sourceBasepoint ht ht')) :
    Path (sourceBasepoint ht ht') (sourceBasepoint ht ht') :=
  (γ.map (sourceReflection t).continuous).cast (sourceReflection_base ht ht') (sourceReflection_base ht ht')

private theorem conj_lineMap (a b : ℂ) (u : ℝ) :
    conj (AffineMap.lineMap a b u) = AffineMap.lineMap (conj a) (conj b) u := by
  simp [AffineMap.lineMap_apply_module, Complex.real_smul]

private theorem conj_circleMap_positive (p : ℂ) (r u : ℝ) : conj (circleMap p r (Real.pi + 2 * Real.pi * u)) =
      circleMap (conj p) r (Real.pi + 2 * Real.pi * (1 - u)) := by
  rw [conj_circleMap]
  rw [show Real.pi + 2 * Real.pi * (1 - u) = -(Real.pi + 2 * Real.pi * u) + 2 * Real.pi + 2 * Real.pi by ring,
    periodic_circleMap, periodic_circleMap]

theorem reflect_directedSourceLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} {γ δ : Path (sourceBasepoint ht ht') (sourceBasepoint ht ht')}
    (hγ : IsDirectedSourceLoop p γ) (hδ : IsDirectedSourceLoop (conj p) δ) :
    (reflectSourceLoop ht ht' γ).Homotopic δ.symm := by
  obtain ⟨a, T, R, hT, hR, rfl⟩ := hγ
  obtain ⟨b, T', R', hT', hR', rfl⟩ := hδ
  let H := sourceReflection t
  have hab : b = H a := by
    apply Subtype.ext
    change (b : ℂ) = conj (a : ℂ)
    have ha : (a : ℂ) = p - ((t / 5 : ℝ) : ℂ) := by simpa using hT 1
    have hb : (b : ℂ) = conj p - ((t / 5 : ℝ) : ℂ) := by simpa using hT' 1
    rw [ha, hb, map_sub, Complex.conj_ofReal]
  let U := (T.map H.continuous).cast (sourceReflection_base ht ht') hab
  let V := (R.map H.continuous).cast hab hab
  have hU : U = T' := by
    apply Path.ext
    funext u
    apply Subtype.ext
    change conj (T u : ℂ) = (T' u : ℂ)
    rw [hT, hT', conj_lineMap, map_sub, Complex.conj_ofReal, conj_neg_half]
  have hV : V = R'.symm := by
    apply Path.ext
    funext u
    apply Subtype.ext
    change conj (R u : ℂ) = (R' (unitInterval.symm u) : ℂ)
    rw [hR, hR', unitInterval.coe_symm_eq, conj_circleMap_positive]
  have hcon : reflectSourceLoop ht ht' ((T.trans R).trans T.symm) = (U.trans V).trans U.symm := by
    unfold reflectSourceLoop
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]; rfl
  rw [hcon, hU, hV, Path.trans_symm, Path.trans_symm, Path.symm_symm]
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

theorem sourceReflection_gammaZero {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    (reflectSourceLoop ht ht' (sourceGammaZero ht ht')).Homotopic (sourceGammaZero ht ht').symm :=
  reflect_directedSourceLoop ht ht' (sourceGammaZero_directed ht ht')
    (by simpa using sourceGammaZero_directed ht ht')

theorem sourceReflection_gammaPlus {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    (reflectSourceLoop ht ht' (sourceGammaPlus ht ht')).Homotopic (sourceGammaMinus ht ht').symm :=
  reflect_directedSourceLoop ht ht' (sourceGammaPlus_directed ht ht')
    (by rw [conj_upper]; exact sourceGammaMinus_directed ht ht')

theorem reflected_source_image_apply {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} (hf : MarkedCompetitor t f) (hreal : ∀ z ∈ ball (0 : ℂ) 1, f (conj z) = conj (f z))
    (γ : Path (sourceBasepoint ht ht') (sourceBasepoint ht ht')) (u : I) :
    (((reflectSourceLoop ht ht' γ).map (sourceMap hf).continuous) u : ℂ) =
      conj (((γ.map (sourceMap hf).continuous) u : ℂ)) := by
  change f (conj (γ u : ℂ)) = conj (f (γ u : ℂ))
  exact hreal _ (mem_ball_zero_iff.mpr (γ u).property.1)

end BelgianChocolate.SourceDiskPaths
