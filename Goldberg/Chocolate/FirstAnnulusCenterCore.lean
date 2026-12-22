import Goldberg.Chocolate.FirstAnnulusEmbedding
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Goldberg.Chocolate.FirstAnnulusStrip
import Goldberg.Shared.FirstAnnulusMatrix
import Goldberg.Shared.ModularLambdaCovering

namespace BelgianChocolate.FirstAnnulus
open Complex Metric Set unitInterval
open BelgianChocolate.FirstAnnulusPaths BelgianChocolate.FirstAnnulusHomotopySupport

private theorem cut_of_strict_im {t : ℝ} {z : ℂ} (hz : z ∈ ball 0 (1/t))
    (hi : z.im ≠ 0) : z ∈ cutDomain t := by
  refine ⟨mem_ball_zero_iff.mp hz, fun h ↦ hi h.1, ?_, ?_⟩
  · intro he
    exact hi (by simp [he])
  · intro he
    exact hi (by simp [he])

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
  have hs : cutDomain t ⊆ ball (0:ℂ) (1/t) := fun _ hx ↦ mem_ball_zero_iff.mpr hx.1
  have hp : p.Homotopic (γ.subpath 0 halfTurn) := by
    apply homotopic_of_weak_strict_linear_side (convex_ball (0:ℂ) (1/t)) hs imCLM.toLinearMap
    · intro z hz hi
      exact cut_of_strict_im hz (ne_of_gt hi)
    · exact hup
    · intro u hu₀ hu₁
      exact referenceLoop_upper_im ht ht' (param_mem hu₀ hu₁)
  have hq : q.Homotopic (γ.subpath halfTurn 1) := by
    apply homotopic_of_weak_strict_linear_side (convex_ball (0:ℂ) (1/t)) hs (-imCLM.toLinearMap)
    · intro z hz hi
      exact cut_of_strict_im hz (ne_of_lt (neg_pos.mp hi))
    · intro u hu₀ hu₁
      exact neg_nonneg.mpr (hlo u hu₀ hu₁)
    · intro u hu₀ hu₁
      exact neg_pos.mpr (referenceLoop_lower_im ht ht' (param_mem hu₀ hu₁))
  exact (hp.hcomp hq).trans (referenceLoop_halves ht ht')

end BelgianChocolate.FirstAnnulus

namespace BelgianChocolate.FirstAnnulus
open Complex Metric Set unitInterval BelgianChocolate.FirstAnnulusPaths

private theorem link_of_real_gate {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {a b : cutDomain t} {x y : ℝ} (ha : (a:ℂ)=(x:ℂ)) (hb : (b:ℂ)=(y:ℂ)) (hbox : uIcc x y ⊆ Icc (-5/4:ℝ) (1/4))
    (hne : ∀ z ∈ uIcc x y, z ≠ 0 ∧ z ≠ -1) :
    ∃ p : Path a b, ∀ u, (p u : ℂ).im = 0 := by
  have hia : (a:ℂ).im=0 := by rw [ha]; rfl
  have hib : (b:ℂ).im=0 := by rw [hb]; rfl
  have hr : (a:ℂ).re = x := by rw [ha]; rfl
  have hr' : (b:ℂ).re = y := by rw [hb]; rfl
  have b₁ : uIcc (a:ℂ).re (b:ℂ).re ⊆ Icc (-5/4:ℝ) (1/4) := by rwa [hr,hr']
  have b₂ : ∀ z ∈ uIcc (a:ℂ).re (b:ℂ).re, z ≠ 0 ∧ z ≠ -1 := by rwa [hr,hr']
  exact ⟨realLink ht ht' hia hib b₁ b₂, realLink_im ht ht' hia hib b₁ b₂⟩

/-- Turn the two actual outer real crossings into the fixed reference gates by paths on the real intervals. -/
theorem outerGateLinks {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    (∃ r : Path (referenceLoop ht ht' 0) (round ht ht' (p:=0) (Or.inl rfl) quarter), ∀ u, (r u : ℂ).im = 0) ∧
    (∃ l : Path (round ht ht' (p:=-1) (Or.inr rfl) threeQuarters)
      (referenceLoop ht ht' halfTurn), ∀ u, (l u : ℂ).im = 0) := by
  have hg := referenceLoop_gate_values ht ht'
  constructor
  · apply link_of_real_gate ht ht' (x:=1/4) (y:=1/5)
    · simpa using hg.1
    · rw [round_quarter]; norm_num
    · rw [uIcc_of_ge (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    · intro z hz
      rw [uIcc_of_ge (by norm_num)] at hz; exact ⟨by linarith [hz.1],by linarith [hz.1]⟩
  · apply link_of_real_gate ht ht' (x:=-6/5) (y:=-5/4)
    · rw [round_threeQuarters]; norm_num
    · simpa using hg.2.1
    · rw [uIcc_of_ge (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    · intro z hz
      rw [uIcc_of_ge (by norm_num)] at hz; exact ⟨by linarith [hz.2],by linarith [hz.2]⟩

theorem outerGate_reference_class {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    ∃ (r : Path (referenceLoop ht ht' 0) (round ht ht' (p:=0) (Or.inl rfl) quarter))
      (l : Path (round ht ht' (p:=-1) (Or.inr rfl) threeQuarters) (referenceLoop ht ht' halfTurn)),
    let A := rightApproach ht ht' (p:=0) (Or.inl rfl)
    let B := leftApproach ht ht' (p:=-1) (Or.inr rfl)
    let γ := referenceLoop ht ht'
    let e : γ 1 = γ 0 := γ.target.trans γ.source.symm
    (((r.trans (upperBridge ht ht')).trans l).trans
      (((l.symm.trans B.symm).trans A).trans (r.symm.cast rfl e))).Homotopic
      (γ.cast γ.source γ.target) := by
  obtain ⟨⟨r,hr⟩,⟨l,hl⟩⟩ := outerGateLinks ht ht'
  refine ⟨r,l,?_⟩
  dsimp only
  apply reference_class_of_weak_half_paths
  · intro u _ _
    apply path_trans_property (P := fun z : cutDomain t ↦ 0 ≤ (z:ℂ).im) _ (fun v ↦ (hl v).ge)
    exact path_trans_property (P := fun z : cutDomain t ↦ 0 ≤ (z:ℂ).im)
      (fun v ↦ (hr v).ge) (upperBridge_im_nonneg ht ht')
  · intro u _ _
    let A := rightApproach ht ht' (p:=0) (Or.inl rfl)
    let B := leftApproach ht ht' (p:=-1) (Or.inr rfl)
    let P : cutDomain t → Prop := fun z ↦ (z:ℂ).im ≤ 0
    have hl' : ∀ v, P (l.symm v) := fun v ↦ (hl (unitInterval.symm v)).le
    have hB : ∀ v, P (B.symm v) := fun v ↦
      leftApproach_im_nonpos ht ht' (Or.inr (rfl : (-1:ℂ) = -1)) (unitInterval.symm v)
    have hA : ∀ v, P (A v) := rightApproach_im_nonpos ht ht' (Or.inl (rfl : (0:ℂ) = 0))
    let γ := referenceLoop ht ht'
    let e : γ 1 = γ 0 := γ.target.trans γ.source.symm
    have hr' : ∀ v, P ((r.symm.cast rfl e) v) := fun v ↦ (hr (unitInterval.symm v)).le
    exact path_trans_property (P := P) (p := (l.symm.trans B.symm).trans A) (q := r.symm.cast rfl e)
      (path_trans_property (P := P) (p := l.symm.trans B.symm) (q := A)
        (path_trans_property (P := P) (p := l.symm) (q := B.symm) hl' hB) hA) hr' u

end BelgianChocolate.FirstAnnulus

namespace BelgianChocolate.FirstAnnulus
open Complex Metric Set unitInterval BelgianChocolate.FirstAnnulusPaths

open Path.Homotopic.Quotient in
private theorem outer_algebra {X : Type*} [TopologicalSpace X] {o R R' r l L : X}
    (e : R' = R) (Q : Path R R') (A : Path o r) (U : Path r l) (B : Path o l) (i : Path R r) (j : Path l L)
    (h : (((i.trans U).trans j).trans (((j.symm.trans B.symm).trans A).trans (i.symm.cast rfl e))).Homotopic Q) :
    ((A.trans U).trans B.symm).Homotopic
      ((((A.trans i.symm).trans (Q.cast rfl e.symm)).trans (A.trans i.symm).symm)) := by
  subst R'
  have hcat := Path.Homotopic.Quotient.eq.mpr h
  change mk (((i.trans U).trans j).trans (((j.symm.trans B.symm).trans A).trans i.symm)) = mk Q at hcat
  apply Path.Homotopic.Quotient.eq.mp
  have c₁ {x y z : X} (f : Path.Homotopic.Quotient x y) (g : Path.Homotopic.Quotient y z) :
      f.symm.trans (f.trans g) = g := by rw [← trans_assoc, symm_trans, refl_trans]
  have c₂ {x y z : X} (f : Path.Homotopic.Quotient x y) (g : Path.Homotopic.Quotient x z) :
      f.trans (f.symm.trans g) = g := by rw [← trans_assoc, trans_symm, refl_trans]
  change mk ((A.trans U).trans B.symm) = mk (((A.trans i.symm).trans Q).trans (A.trans i.symm).symm)
  simp only [Path.trans_symm, Path.symm_symm, mk_trans, mk_symm, ← hcat, trans_assoc, c₁, c₂,
    trans_symm, trans_refl]

theorem pairWord_reference {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    let γ := referenceLoop ht ht'
    ∃ tail : Path (basepoint ht) (γ 0), (pairWord ht ht').Homotopic
      ((tail.trans (γ.cast γ.source γ.source)).trans tail.symm) := by
  let γ := referenceLoop ht ht'
  obtain ⟨r,l,h⟩ := outerGate_reference_class ht ht'
  let A := rightApproach ht ht' (p:=0) (Or.inl rfl)
  let B := leftApproach ht ht' (p:=-1) (Or.inr rfl)
  let e : γ 1 = γ 0 := γ.target.trans γ.source.symm
  refine ⟨A.trans r.symm, (pairWord_homotopic_upperBridge ht ht').trans ?_⟩
  exact outer_algebra e (γ.cast γ.source γ.target) A (upperBridge ht ht') B r l h

end BelgianChocolate.FirstAnnulus

/-! The source-domain homotopy for the actual positive core of the first annulus. -/

namespace BelgianChocolate.FirstAnnulus

open BelgianChocolate.FirstAnnulusPaths

theorem cast_tailed_loop {X : Type*} [TopologicalSpace X] {b c d : X}
    (q : Path b d) (loop : Path c c) (e : d = c) :
    let q' := q.cast rfl e.symm
    ((q'.trans loop).trans q'.symm) = ((q.trans (loop.cast e e)).trans q.symm) := by
  subst d
  rfl

open Path.Homotopic.Quotient in
/-- With the specified tails and orientations, the actual positive core has
the marked pair-word class after transport to the marked basepoint. -/
theorem firstAnnulus_core_pairWord {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10) :
    let core := positiveCircleLoop.map (coreCircle t ht ht').continuous
    ∃ tail : Path (basepoint ht) (core 0),
      ((tail.trans (core.cast core.source core.source)).trans tail.symm).Homotopic (pairWord ht ht') := by
  let H := coreToReferenceHomotopy t ht ht'
  let core := positiveCircleLoop.map (coreCircle t ht ht').continuous
  let ref := referenceLoop ht ht'
  obtain ⟨q, hq⟩ := pairWord_reference ht ht'
  let r := H.evalAt 1
  let q' := q.cast rfl ref.source.symm
  have hq' : (pairWord ht ht').Homotopic ((q'.trans ref).trans q'.symm) := by
    rw [cast_tailed_loop q ref ref.source]; exact hq
  have hr : ((r.trans ref).trans r.symm).Homotopic core := core_reference_tailed ht ht'
  refine ⟨(q'.trans r.symm).cast rfl core.source, ?_⟩
  rw [← cast_tailed_loop ((q'.trans r.symm).cast rfl core.source) core core.source]
  have htail : ((q'.trans r.symm).cast rfl core.source).cast rfl core.source.symm =
      q'.trans r.symm := by ext u; rfl
  rw [htail]
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.eq.mpr hq']
  have hsym : mk (q'.trans r.symm).symm = (mk r).trans (mk q').symm := by
    rw [Path.trans_symm, Path.symm_symm, mk_trans, mk_symm]
  simp only [mk_trans, hsym, mk_symm]
  have hrq := Path.Homotopic.Quotient.eq.mpr hr
  simp only [mk_trans, mk_symm] at hrq
  rw [← hrq]
  have cancel {a b c : cutDomain t} (f : Path.Homotopic.Quotient a b) (g : Path.Homotopic.Quotient b c) :
      f.symm.trans (f.trans g) = g := by
    rw [← trans_assoc, symm_trans, refl_trans]
  simp only [trans_assoc, cancel]

end BelgianChocolate.FirstAnnulus

namespace BelgianChocolate
open Set Metric Topology unitInterval

private theorem translatedCircle_mem {a b c : ℂ} (hc0 : c ≠ 0) (hcB : ‖c‖ < ‖b - a‖) (u : Circle) :
    a + c * (u : ℂ) ∈ ({a, b}ᶜ : Set ℂ) := by
  have hnorm : ‖a + c * (u : ℂ) - a‖ = ‖c‖ := by simp
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · intro he
    rw [he, sub_self, norm_zero] at hnorm; exact hc0 (norm_eq_zero.mp hnorm.symm)
  · intro he
    rw [he] at hnorm; exact (ne_of_lt hcB) hnorm.symm

/-- A positively oriented circle in the twice-punctured plane, encoded by its
nonzero complex radius and initial angle. -/
noncomputable def translatedCircle {a b c : ℂ}
    (hc0 : c ≠ 0) (hcB : ‖c‖ < ‖b - a‖) : C(Circle, ({a,b}ᶜ : Set ℂ)) :=
  ⟨fun u ↦ ⟨a + c * (u : ℂ), translatedCircle_mem hc0 hcB u⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- Two positive circles about the same puncture are freely homotopic if
their radii are smaller than the distance to the other puncture. -/
theorem translatedCircle_homotopy {a b c d : ℂ} (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hcB : ‖c‖ < ‖b - a‖) (hdB : ‖d‖ < ‖b - a‖) :
    Nonempty ((translatedCircle hc0 hcB).Homotopy (translatedCircle hd0 hdB)) := by
  let R (s : unitInterval) := (1 - (s : ℝ)) * ‖c‖ + (s : ℝ) * ‖d‖
  let A (s : unitInterval) := (1 - (s : ℝ)) * Complex.arg c + (s : ℝ) * Complex.arg d
  let k (s : unitInterval) := (R s : ℂ) * Complex.exp ((A s : ℂ) * Complex.I)
  have hR (s : unitInterval) : 0 < R s ∧ R s < ‖b - a‖ := by
    have hc := norm_pos_iff.mpr hc0
    have hd := norm_pos_iff.mpr hd0
    have h0 : 0 ≤ (s : ℝ) := s.property.1
    have h1 : (s : ℝ) ≤ 1 := s.property.2
    constructor
    · change 0 < (1 - (s : ℝ)) * ‖c‖ + (s : ℝ) * ‖d‖
      rcases eq_or_lt_of_le h0 with he | hl
      · rw [he.symm, sub_zero, one_mul, zero_mul, add_zero]
        exact hc
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr h1) hc.le) (mul_pos hl hd)
    · change (1 - (s : ℝ)) * ‖c‖ + (s : ℝ) * ‖d‖ < ‖b - a‖
      have hM : max ‖c‖ ‖d‖ < ‖b - a‖ := max_lt hcB hdB
      calc
        _ ≤ (1 - (s : ℝ)) * max ‖c‖ ‖d‖ + (s : ℝ) * max ‖c‖ ‖d‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr h1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
        _ = max ‖c‖ ‖d‖ := by ring
        _ < ‖b - a‖ := hM
  have hnorm (s : unitInterval) : ‖k s‖ = R s := by
    simp [k, Complex.norm_exp, Complex.mul_re, abs_of_pos (hR s).1]
  have hmem (s : unitInterval) (u : Circle) : a + k s * (u : ℂ) ∈ ({a,b}ᶜ : Set ℂ) :=
    translatedCircle_mem (norm_pos_iff.mp ((hnorm s).symm ▸ (hR s).1)) ((hnorm s).symm ▸ (hR s).2) u
  have hK : Continuous k := by unfold k R A; fun_prop
  have hK0 : k 0 = c := by simp [k, R, A]
  have hK1 : k 1 = d := by simp [k, R, A]
  refine ⟨{
    toFun := fun su ↦ ⟨a + k su.1 * (su.2 : ℂ), hmem su.1 su.2⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun u ↦ Subtype.ext (by change a + k 0 * _ = a + c * _; rw [hK0])
    map_one_left := fun u ↦ Subtype.ext (by change a + k 1 * _ = a + d * _; rw [hK1])
  }⟩

end BelgianChocolate

namespace BelgianChocolate

open Set Filter Metric Topology unitInterval

/-- Near a simple preimage, the image of a sufficiently small source circle
deforms to the positively oriented complex-linear circle about its value.
The deformation avoids both the center and a specified second puncture. -/
theorem simplePreimage_circleHomotopy {f : ℂ → ℂ} {p d b : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hcont : ContinuousOn f (ball p ε)) (hder : HasDerivAt f d p) (hd : d ≠ 0) (hb : b ≠ f p) :
    ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, ∃ F G : C(Circle, ({f p, b}ᶜ : Set ℂ)),
        (∀ u : Circle, (F u : ℂ) = f (p + (r : ℂ) * (u : ℂ))) ∧
        (∀ u : Circle, (G u : ℂ) = f p + ((r : ℂ) * (u : ℂ)) * d) ∧ Nonempty (F.Homotopy G) := by
  let a := f p
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hbpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.mp (hder.isLittleO.bound (half_pos hdpos))
  let δ := min ε (min η (‖b - a‖ / (2 * (‖d‖ + 1))))
  have hδ : 0 < δ := lt_min hε (lt_min hη (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro r hr
  have hrε : r < ε := hr.2.trans_le (min_le_left ..)
  have hrη : r < η := hr.2.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hrB : r < ‖b - a‖ / (2 * (‖d‖ + 1)) := hr.2.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hbig : r * (2 * (‖d‖ + 1)) < ‖b - a‖ := (lt_div_iff₀ (by positivity)).mp hrB
  let z (u : Circle) := p + (r : ℂ) * (u : ℂ)
  let g (u : Circle) := a + ((r : ℂ) * (u : ℂ)) * d
  have hzn (u : Circle) : ‖z u - p‖ = r := by simp [z, abs_of_pos hr.1]
  have hgn (u : Circle) : ‖g u - a‖ = r * ‖d‖ := by simp [g, abs_of_pos hr.1]
  have herr (u : Circle) : ‖f (z u) - g u‖ ≤ (‖d‖ / 2) * r := by
    have hz : dist (z u) p < η := by rw [dist_eq_norm, hzn]; exact hrη
    have h := hηb hz
    change ‖f (z u) - f p - (z u - p) • d‖ ≤ ‖d‖ / 2 * ‖z u - p‖ at h
    rw [hzn] at h
    have he : f (z u) - g u = f (z u) - f p - (z u - p) • d := by
      simp only [z, g, a, add_sub_cancel_left, smul_eq_mul]; ring
    simpa only [← he] using h
  have hgb (u : Circle) : g u ∈ ball a ‖b - a‖ := by
    rw [mem_ball, dist_eq_norm, hgn]; nlinarith [mul_pos hr.1 hdpos]
  have hfb (u : Circle) : f (z u) ∈ ball a ‖b - a‖ := by
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel (f (z u)) (g u) a]
    have h := norm_add_le (f (z u) - g u) (g u - a)
    rw [hgn] at h; nlinarith [herr u, mul_pos hr.1 hdpos]
  let L (s : unitInterval) (u : Circle) := (1 - (s : ℝ)) • f (z u) + (s : ℝ) • g u
  have hmem (s : unitInterval) (u : Circle) : L s u ∈ ({a,b}ᶜ : Set ℂ) := by
    have hnorm : ‖L s u - g u‖ ≤ (‖d‖ / 2) * r := by
      have he : L s u - g u = (1 - (s : ℝ)) • (f (z u) - g u) := by
        simp only [L, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.property.1])).trans (herr u)
    have hna : L s u ≠ a := by
      intro he
      rw [he, norm_sub_rev, hgn] at hnorm; nlinarith [mul_pos hr.1 hdpos]
    have hball : L s u ∈ ball a ‖b - a‖ :=
      (convex_ball a ‖b - a‖) (hfb u) (hgb u) (sub_nonneg.mpr s.property.2)
        s.property.1 (by ring)
    have hnb : L s u ≠ b := by
      intro he
      rw [he, mem_ball, dist_eq_norm] at hball; exact (lt_irrefl _) hball
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using ⟨hna, hnb⟩
  have hcZ : Continuous z := by unfold z; fun_prop
  have hcF : Continuous (f ∘ z) :=
    hcont.comp_continuous hcZ (fun u ↦ by rw [mem_ball, dist_eq_norm, hzn]; exact hrε)
  have hcG : Continuous g := by unfold g; fun_prop
  have hFmem (u : Circle) : f (z u) ∈ ({a,b}ᶜ : Set ℂ) := by simpa [L] using hmem 0 u
  have hGmem (u : Circle) : g u ∈ ({a,b}ᶜ : Set ℂ) := by simpa [L] using hmem 1 u
  let F : C(Circle, ({a,b}ᶜ : Set ℂ)) := ⟨fun u ↦ ⟨f (z u), hFmem u⟩, hcF.subtype_mk _⟩
  let G : C(Circle, ({a,b}ᶜ : Set ℂ)) := ⟨fun u ↦ ⟨g u, hGmem u⟩, hcG.subtype_mk _⟩
  refine ⟨F, G, fun _ ↦ rfl, fun _ ↦ rfl, ⟨{
    toFun := fun su ↦ ⟨L su.1 su.2, hmem su.1 su.2⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · apply Continuous.subtype_mk
    change Continuous (fun su : unitInterval × Circle ↦
      (1 - (su.1 : ℝ)) • (f ∘ z) su.2 + (su.1 : ℝ) • g su.2)
    have ht : Continuous (fun su : unitInterval × Circle ↦ (su.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (hcF.comp continuous_snd)).add (ht.smul (hcG.comp continuous_snd))
  · intro u
    apply Subtype.ext
    simp [L, F]
  · intro u
    apply Subtype.ext
    simp [L, G]

/-- The small image circle can be straightened to any prescribed positively
oriented circle of admissible radius around the same puncture. -/
theorem simplePreimage_circleHomotopy_to_circle {f : ℂ → ℂ} {p d b c : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hcont : ContinuousOn f (ball p ε)) (hder : HasDerivAt f d p) (hd : d ≠ 0)
    (hc : c ≠ 0) (hcB : ‖c‖ < ‖b - f p‖) :
    ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, ∃ F : C(Circle, ({f p, b}ᶜ : Set ℂ)),
        (∀ u : Circle, (F u : ℂ) = f (p + (r : ℂ) * (u : ℂ))) ∧
        Nonempty (F.Homotopy (translatedCircle hc hcB)) := by
  have hn : 0 < ‖b - f p‖ := (norm_nonneg c).trans_lt hcB
  have hb : b ≠ f p := sub_ne_zero.mp (norm_pos_iff.mp hn)
  obtain ⟨δ₀, hδ₀, h⟩ := simplePreimage_circleHomotopy hε hcont hder hd hb
  let δ := min δ₀ (‖b - f p‖ / ‖d‖)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  refine ⟨δ, lt_min hδ₀ (div_pos hn hdpos), ?_⟩
  intro r hr
  obtain ⟨F, G, hF, hG, ⟨H⟩⟩ := h r ⟨hr.1, hr.2.trans_le (min_le_left ..)⟩
  have hr' : r < ‖b - f p‖ / ‖d‖ := hr.2.trans_le (min_le_right ..)
  have hk : (r : ℂ) * d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') hd
  have hkB : ‖(r : ℂ) * d‖ < ‖b - f p‖ := by simpa [abs_of_pos hr.1] using (lt_div_iff₀ hdpos).mp hr'
  have he : G = translatedCircle hk hkB := by
    ext u
    change (G u : ℂ) = f p + ((r : ℂ) * d) * (u : ℂ)
    rw [hG]; ring
  rw [he] at H
  obtain ⟨K⟩ := translatedCircle_homotopy hk hc hkB hcB
  exact ⟨F, hF, ⟨H.trans K⟩⟩

end BelgianChocolate

namespace BelgianChocolate.FirstAnnulusPaths
open Complex Metric Set unitInterval
open BelgianChocolate.FirstAnnulus (positiveCircleLoop)

private noncomputable def markedCircleValue (p : ℂ) (r : ℝ) (u : Circle) : ℂ :=
  p + (r : ℂ) * (-Complex.I * (u : ℂ))

private theorem markedCircleValue_mem {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} (hp : p = 0 ∨ p = -1) (hr : 0 < r) (hr' : r ≤ 1 / 5) (u : Circle) :
    markedCircleValue p r u ∈ cutDomain t := by
  let w := markedCircleValue p r u
  have hd : ‖w - p‖ = r := by simp [w, markedCircleValue, abs_of_pos hr]
  have hR : (10 : ℝ) ≤ 1 / t := (le_div_iff₀ ht).mpr (by linarith)
  have hnp : ‖p‖ ≤ 1 := by rcases hp with rfl | rfl <;> norm_num
  have hrp : p.re ≤ 0 := by rcases hp with rfl | rfl <;> norm_num
  have hnorm : ‖w‖ < 1 / t := by
    have h := norm_add_le (w - p) p
    rw [sub_add_cancel, hd] at h; linarith
  have hre : w.re < 1 := by
    have h := Complex.re_le_norm (w - p)
    rw [Complex.sub_re, hd] at h; linarith
  refine ⟨hnorm, fun h ↦ (not_le_of_gt hre) h.2.1, ?_, ?_⟩
  · intro he
    change w = _ at he
    rw [he] at hd
    rcases hp with rfl | rfl <;> norm_num at hd <;> linarith
  · intro he
    change w = _ at he
    rw [he] at hd
    rcases hp with rfl | rfl <;> norm_num at hd <;> linarith

/-- A positive marked circle of any smaller radius, starting below the
puncture just as the fixed loop in the source coordinates does. -/
noncomputable def smallMarkedCircle {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} (hp : p = 0 ∨ p = -1) (hr : 0 < r) (hr' : r ≤ 1 / 5) :
    C(Circle, cutDomain t) :=
  ⟨fun u ↦ ⟨markedCircleValue p r u, markedCircleValue_mem ht ht' hp hr hr' u⟩,
    Continuous.subtype_mk (by unfold markedCircleValue; fun_prop) _⟩

/-- The whole radial deformation stays in the original cut-and-punctured
source domain, with its positive orientation unchanged. -/
noncomputable def shrinkMarkedCircle {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} (hp : p = 0 ∨ p = -1) (hr : 0 < r) (hr' : r ≤ 1 / 5) :
    (smallMarkedCircle ht ht' hp (by norm_num : (0 : ℝ) < 1 / 5) le_rfl).Homotopy
      (smallMarkedCircle ht ht' hp hr hr') := by
  let R (s : unitInterval) := (1 - (s : ℝ)) * (1 / 5) + (s : ℝ) * r
  have hRpos (s : unitInterval) : 0 < R s := by
    change 0 < (1 - (s : ℝ)) * (1 / 5) + (s : ℝ) * r
    rcases eq_or_lt_of_le s.property.1 with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr s.property.2) (by norm_num)) (mul_pos h hr)
  have hRle (s : unitInterval) : R s ≤ 1 / 5 := by
    calc
      R s ≤ (1 - (s : ℝ)) * (1 / 5) + (s : ℝ) * (1 / 5) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' s.property.1)
      _ = _ := by ring
  have hcont : Continuous R := by unfold R; fun_prop
  refine {
    toFun := fun su ↦ ⟨markedCircleValue p (R su.1) su.2,
      markedCircleValue_mem ht ht' hp (hRpos su.1) (hRle su.1) su.2⟩
    continuous_toFun := Continuous.subtype_mk (by unfold markedCircleValue; fun_prop) _
    map_zero_left := fun u ↦ Subtype.ext (by simp [smallMarkedCircle, R])
    map_one_left := fun u ↦ Subtype.ext (by simp [smallMarkedCircle, R])
  }

/-- At radius one fifth the positively parameterized circle agrees pointwise
with the actual round part of each marked path. -/
theorem round_eq_smallMarkedCircle_positiveLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {p : ℂ} (hp : p = 0 ∨ p = -1) (u : unitInterval) :
    round ht ht' hp u = smallMarkedCircle ht ht' hp (by norm_num : (0 : ℝ) < 1 / 5) le_rfl
        (positiveCircleLoop u) := by
  apply Subtype.ext
  change circleMap p (1 / 5) (-(Real.pi / 2) + 2 * Real.pi * (u : ℝ)) =
    markedCircleValue p (1 / 5) (positiveCircleLoop u)
  unfold circleMap markedCircleValue
  have he : (positiveCircleLoop u : ℂ) = Complex.exp (((2 * Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I) := rfl
  rw [he]
  simp only [Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
    ← neg_div, Complex.exp_neg_pi_div_two_mul_I]

end BelgianChocolate.FirstAnnulusPaths

namespace BelgianChocolate.FirstAnnulusPaths

open Complex Metric Set Topology
open BelgianChocolate (translatedCircle simplePreimage_circleHomotopy_to_circle)

/-- The actual marked circle in the cut source domain goes around its simple
image puncture positively. The marked radius and its initial phase are built
into the statement. -/
theorem markedCircle_image_homotopy {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} {p d b c : ℂ} (hp : p = 0 ∨ p = -1) (hε : 0 < ε) (hcont : ContinuousOn f (ball p ε))
    (hder : HasDerivAt f d p) (hd : d ≠ 0) (F : C(cutDomain t, ({f p, b}ᶜ : Set ℂ)))
    (hF : ∀ z : cutDomain t, (F z : ℂ) = f (z : ℂ)) (hc : c ≠ 0) (hcB : ‖c‖ < ‖b - f p‖) :
    Nonempty ((F.comp (smallMarkedCircle ht ht' hp (by norm_num : (0 : ℝ) < 1 / 5) le_rfl)).Homotopy
        (translatedCircle hc hcB)) := by
  let rot : C(Circle, Circle) := ⟨fun u ↦ Circle.exp (-(Real.pi / 2)) * u, continuous_const.mul continuous_id⟩
  have hrot (u : Circle) : (rot u : ℂ) = -Complex.I * (u : ℂ) := by
    change ((Circle.exp (-(Real.pi / 2)) * u : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, ← neg_div, Complex.exp_neg_pi_div_two_mul_I]
  have hci : c * Complex.I ≠ 0 := mul_ne_zero hc Complex.I_ne_zero
  have hciB : ‖c * Complex.I‖ < ‖b - f p‖ := by simpa using hcB
  obtain ⟨δ, hδ, hlocal⟩ := simplePreimage_circleHomotopy_to_circle hε hcont hder hd hci hciB
  let r := min δ (1 / 5 : ℝ) / 2
  have hmin : 0 < min δ (1 / 5 : ℝ) := lt_min hδ (by norm_num)
  have hr : 0 < r := half_pos hmin
  have hrδ : r < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hr₁ : r ≤ 1 / 5 := (half_le_self hmin.le).trans (min_le_right _ _)
  obtain ⟨G, hG, ⟨H⟩⟩ := hlocal r ⟨hr, hrδ⟩
  let small := smallMarkedCircle ht ht' hp hr hr₁
  have hstart : F.comp small = G.comp rot := by
    ext u
    change (F (small u) : ℂ) = (G (rot u) : ℂ)
    rw [hF, hG, hrot]; rfl
  have hend : (translatedCircle hci hciB).comp rot = translatedCircle hc hcB := by
    ext u
    change f p + (c * Complex.I) * (rot u : ℂ) = f p + c * (u : ℂ)
    rw [hrot]
    have he : (c * Complex.I) * (-Complex.I * (u : ℂ)) = -(c * (u : ℂ)) * (Complex.I * Complex.I) := by ring
    rw [he, Complex.I_mul_I]; ring
  have H' := H.compContinuousMap rot
  rw [← hstart, hend] at H'
  exact ⟨((ContinuousMap.Homotopy.refl F).comp (shrinkMarkedCircle ht ht' hp hr hr₁)).trans H'⟩

/-- After a suitable tail is chosen in the target, the image of the actual
based marked loop is relatively homotopic to the prescribed positive circle. -/
theorem tailedCircle_image_homotopy {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 10)
    {f : ℂ → ℂ} {p d b c : ℂ} (hp : p = 0 ∨ p = -1) (hε : 0 < ε) (hcont : ContinuousOn f (ball p ε))
    (hder : HasDerivAt f d p) (hd : d ≠ 0) (F : C(cutDomain t, ({f p, b}ᶜ : Set ℂ)))
    (hF : ∀ z : cutDomain t, (F z : ℂ) = f (z : ℂ)) (hc : c ≠ 0) (hcB : ‖c‖ < ‖b - f p‖) :
    let G := translatedCircle hc hcB
    ∃ q : Path (F (basepoint ht)) (G 1), ((tailedCircle ht ht' hp).map F.continuous).Homotopic
        ((q.trans (BelgianChocolate.FirstAnnulus.positiveCircleLoop.map G.continuous)).trans
          q.symm) := by
  let S := smallMarkedCircle ht ht' hp (by norm_num : (0 : ℝ) < 1 / 5) le_rfl
  let G := translatedCircle hc hcB
  let γ := BelgianChocolate.FirstAnnulus.positiveCircleLoop
  obtain ⟨H⟩ := markedCircle_image_homotopy ht ht' hp hε hcont hder hd F hF hc hcB
  let r := H.evalAt (1 : Circle)
  let Q := (tail ht ht' hp).map F.continuous
  let C := γ.map (F.comp S).continuous
  have hb : footpoint ht ht' hp = S 1 :=
    ((round ht ht' hp).source.symm.trans (round_eq_smallMarkedCircle_positiveLoop ht ht' hp 0)).trans
      (congrArg S γ.source)
  have hbf : F (footpoint ht ht' hp) = (F.comp S) 1 := congrArg F hb
  let q := Q.cast rfl hbf.symm
  have hloop : (round ht ht' hp).map F.continuous = C.cast hbf hbf := by
    ext u
    change (F (round ht ht' hp u) : ℂ) = (F (S (γ u)) : ℂ)
    rw [round_eq_smallMarkedCircle_positiveLoop]
  have hword : (tailedCircle ht ht' hp).map F.continuous = (q.trans C).trans q.symm := by
    rw [tailedCircle, Path.map_trans, Path.map_trans, ← Path.map_symm, hloop]
    exact (BelgianChocolate.FirstAnnulus.cast_tailed_loop Q C hbf).symm
  let L := γ.map G.continuous
  have hcore : ((r.trans L).trans r.symm).Homotopic C :=
    BelgianChocolate.FirstAnnulusTransport.free_homotopy_tailed_homotopy H γ
  refine ⟨q.trans r, ?_⟩
  rw [hword]
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr hcore
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← h, Path.Homotopic.Quotient.trans_assoc]
  rfl

end BelgianChocolate.FirstAnnulusPaths

/-! Transport from the radius-two marked core to the exponential of the
center line of the logarithmic strip of width `log 17`. -/

namespace BelgianChocolate.FirstAnnulus

open Complex Set unitInterval BelgianChocolate.FirstAnnulusPaths

private noncomputable def centerRadiusAt (a : unitInterval) : ℝ := (1-(a:ℝ))*2+(a:ℝ)*Real.sqrt 17

private theorem centerRadius_mem (a : unitInterval) : centerRadiusAt a ∈ Ioo (1:ℝ) 17 := by
  have hs : Real.sqrt 17 ∈ Ioo (1:ℝ) 17 :=
    ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  exact convex_Ioo (1:ℝ) 17 (show (2:ℝ) ∈ Ioo 1 17 by constructor <;> norm_num)
    hs (sub_nonneg.mpr a.2.2) a.2.1 (by ring)

private theorem centerRadius_circle_mem (a : unitInterval) (ζ : Circle) :
    ((centerRadiusAt a:ℝ):ℂ)*(ζ:ℂ) ∈ annulus17 := by
  have h := centerRadius_mem a
  change ‖_‖ ∈ Ioo (1:ℝ) 17
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    abs_of_pos (zero_lt_one.trans h.1)] using h

private noncomputable def radiusImage {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    C(unitInterval × Circle, cutDomain t) where
  toFun q := ⟨slitDiskInverse (joukowski kappa ((centerRadiusAt q.1 : ℂ)*(q.2 : ℂ))),
    normalized_embedding_mapsTo_cut ht ht' (centerRadius_circle_mem q.1 q.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun q : unitInterval × Circle ↦ (centerRadiusAt q.1 : ℂ)*(q.2 : ℂ)) := by
      unfold centerRadiusAt; fun_prop
    exact normalized_embedding.1.continuousOn.comp_continuous hc (fun q ↦ centerRadius_circle_mem q.1 q.2)

/-- The radius-`√17` circle viewed in the punctured source. -/
noncomputable def stripCenterCircle {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) : C(Circle, cutDomain t) where
  toFun ζ := radiusImage ht ht' (1,ζ)
  continuous_toFun := (radiusImage ht ht').continuous.comp (continuous_const.prodMk continuous_id)

/-- Linear interpolation of the radius gives a free homotopy in the full cut domain. -/
noncomputable def coreToStripCenter {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    (coreCircle t ht ht').Homotopy (stripCenterCircle ht ht') where
  toFun := radiusImage ht ht'
  continuous_toFun := (radiusImage ht ht').continuous
  map_zero_left ζ := by
    apply Subtype.ext
    change slitDiskInverse (joukowski kappa ((centerRadiusAt 0 : ℂ)*(ζ:ℂ))) = coreValue ζ
    simp [centerRadiusAt, coreValue]
  map_one_left _ := rfl

/-- Exponentiating the upward center segment gives one positive turn of radius `√17`. -/
theorem exp_logCenterSegment_zero (u : unitInterval) : Complex.exp (logCenterSegment (Real.log 17) 0 u) =
      (Real.sqrt 17 : ℂ) * (positiveCircleLoop u : ℂ) := by
  change Complex.exp ⟨Real.log 17/2,0+2*Real.pi*(u:ℝ)⟩ =
    (Real.sqrt 17 : ℂ) * Complex.exp (((2*Real.pi*(u:ℝ):ℝ):ℂ)*Complex.I)
  rw [zero_add, Complex.mk_eq_add_mul_I, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half,
    Real.exp_log (by norm_num : (0:ℝ)<17)]

/-- This pointwise formula connects the loop used by covering transport to the
actual projected exponential strip segment used by the length estimate. -/
theorem stripCenterCircle_positiveLoop {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (u : unitInterval) :
    ((positiveCircleLoop.map (stripCenterCircle ht ht').continuous u : cutDomain t):ℂ) =
      slitDiskInverse (joukowski kappa (Complex.exp (logCenterSegment (Real.log 17) 0 u))) := by
  rw [exp_logCenterSegment_zero]
  change slitDiskInverse (joukowski kappa ((centerRadiusAt 1 : ℂ)*(positiveCircleLoop u:ℂ))) = _
  simp [centerRadiusAt]

private theorem rebase_tailed_loop {X : Type*} [TopologicalSpace X] {b c d : X}
    (q : Path b d) (loop : Path c c) (e : d = c) :
    let q' := q.cast rfl e.symm
    ((q'.trans loop).trans q'.symm) = ((q.trans (loop.cast e e)).trans q.symm) := by
  subst d
  rfl

open Path.Homotopic.Quotient in
/-- The strip center loop carries the marked product in its prescribed positive order. -/
theorem stripCenter_pairWord {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    let γ := positiveCircleLoop.map (stripCenterCircle ht ht').continuous
    ∃ q : Path (basepoint ht) (stripCenterCircle ht ht' 1),
      ((q.trans γ).trans q.symm).Homotopic (pairWord ht ht') := by
  let core := positiveCircleLoop.map (coreCircle t ht ht').continuous
  let γ := positiveCircleLoop.map (stripCenterCircle ht ht').continuous
  let H := coreToStripCenter ht ht'
  let r := H.evalAt 1
  obtain ⟨p,hp⟩ := firstAnnulus_core_pairWord ht ht'
  let p' := p.cast rfl core.source.symm
  have hp' : ((p'.trans core).trans p'.symm).Homotopic (pairWord ht ht') := by
    rw [rebase_tailed_loop p core core.source]; exact hp
  have hr : ((r.trans γ).trans r.symm).Homotopic core :=
    FirstAnnulusTransport.free_homotopy_tailed_homotopy H positiveCircleLoop
  refine ⟨p'.trans r, ?_⟩
  apply Path.Homotopic.Quotient.eq.mp
  rw [← Path.Homotopic.Quotient.eq.mpr hp']
  have he := Path.Homotopic.Quotient.eq.mpr hr
  simp only [Path.trans_symm, mk_trans, mk_symm, trans_assoc] at he ⊢
  rw [← he]; simp only [trans_assoc]
  rfl

/-- Covering transport along the projected center segment equals transport
along the two positive marked loops after transport along the source tail. -/
theorem stripCenter_monodromy_pairWord {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (hp : IsCoveringMap p) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (f : C(cutDomain t,X)) (e : p ⁻¹' {f (basepoint ht)}) :
    let γ := positiveCircleLoop.map (stripCenterCircle ht ht').continuous
    ∃ q : Path (basepoint ht) (stripCenterCircle ht ht' 1),
      hp.monodromy (.mk (γ.map f.continuous)) (hp.monodromy (.mk (q.map f.continuous)) e) =
        hp.monodromy (.mk (q.map f.continuous)) (hp.monodromy (.mk ((gammaPlus ht ht').map f.continuous))
            (hp.monodromy (.mk ((gammaZero ht ht').map f.continuous)) e)) := by
  obtain ⟨q,hq⟩ := stripCenter_pairWord ht ht'
  exact ⟨q, FirstAnnulusTransport.monodromy_mapped_core_of_tailed_homotopy
    hp f q _ (gammaZero ht ht') (gammaPlus ht ht') hq e⟩

open Complex Set unitInterval
open scoped MatrixGroups
open BelgianChocolate.FirstAnnulusPaths

/-- A competitor in the normalized, slit source coordinates, regarded as a
continuous map into the chosen range of the covering. -/
noncomputable def cutCompetitor {t : ℝ} {X : Set ℂ} (φ : ℂ → ℂ)
    (hd : DifferentiableOn ℂ φ (cutDomain t)) (hm : MapsTo φ (cutDomain t) X) :
    C(cutDomain t, X) where
  toFun z := ⟨φ z,hm z.property⟩
  continuous_toFun := hd.continuousOn.domRestrict.subtype_mk _

/-- The two marked labels are based at the same lift. Their ordered product
acts on the lift reached by following the tail to the true strip center. -/
theorem stripCenter_deck_product {X E G : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Group G] [MulAction G E] {P : E → X} (hp : IsQuotientCoveringMap P G)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) (f : C(cutDomain t, X)) (e : P ⁻¹' {f (basepoint ht)}) (g₀ gPlus : G)
    (h₀ : hp.isCoveringMap.monodromy (.mk ((gammaZero ht ht').map f.continuous)) e = hp.toPermFiber _ g₀ e)
    (hPlus : hp.isCoveringMap.monodromy (.mk ((gammaPlus ht ht').map f.continuous)) e =
      hp.toPermFiber _ gPlus e) :
    let γ := positiveCircleLoop.map (stripCenterCircle ht ht').continuous
    ∃ q : Path (basepoint ht) (stripCenterCircle ht ht' 1),
      let e' := hp.isCoveringMap.monodromy (.mk (q.map f.continuous)) e
      hp.isCoveringMap.monodromy (.mk (γ.map f.continuous)) e' = hp.toPermFiber _ (g₀*gPlus) e' := by
  obtain ⟨q,hq⟩ := stripCenter_monodromy_pairWord hp.isCoveringMap ht ht' f e
  refine ⟨q, ?_⟩
  dsimp only
  rw [hq, ← FirstAnnulusTransport.transport_trans hp.isCoveringMap
    ((gammaZero ht ht').map f.continuous) ((gammaPlus ht ht').map f.continuous) e,
    FirstAnnulusTransport.deck_labels_trans hp _ _ e g₀ gPlus h₀ hPlus, hp.monodromy_toPermFiber]

private theorem cast_monodromy_coe {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {P : E → X} (hp : IsCoveringMap P) {p : E} {a : X} (e : P p = a) (γ : Path a a) :
    (hp.monodromy (.mk (γ.cast e e)) ⟨p,rfl⟩ : E) = (hp.monodromy (.mk γ) ⟨p,e⟩ : E) := by
  subst a
  rfl

/-- The radius-17 trace bound for the product of the two marked source labels.
The strip lift, its positive center loop and its endpoint are constructed from
the competitor and the covering. -/
theorem r17_trace_le_of_marked_labels {X : Set ℂ} (hX : IsOpen X)
    {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    {P : UpperHalfPlane → X} (hp : IsQuotientCoveringMap P G)
    {Q : ℂ → ℂ} (hQ : ∀ z : UpperHalfPlane, Q z = (P z : ℂ))
    (hder : ∀ z : UpperHalfPlane, DifferentiableAt ℂ Q z ∧ deriv Q z ≠ 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (cutDomain t)) (hm : MapsTo φ (cutDomain t) X)
    (e : P ⁻¹' {cutCompetitor φ hd hm (basepoint ht)}) (g₀ gPlus : G)
    (h₀ : hp.isCoveringMap.monodromy (.mk ((gammaZero ht ht').map (cutCompetitor φ hd hm).continuous)) e =
      hp.toPermFiber _ g₀ e)
    (hPlus : hp.isCoveringMap.monodromy (.mk ((gammaPlus ht ht').map (cutCompetitor φ hd hm).continuous)) e =
      hp.toPermFiber _ gPlus e)
    (g : SL(2,ℝ)) (hg : ∀ p : UpperHalfPlane, g • p = (g₀*gPlus) • p) :
    2*Real.arcosh (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace|/2) ≤ 2*Real.pi^2/Real.log 17 := by
  let f := cutCompetitor φ hd hm
  let γ := positiveCircleLoop.map (stripCenterCircle ht ht').continuous
  let δ := γ.map f.continuous
  obtain ⟨q,hq⟩ := stripCenter_deck_product hp ht ht' f e g₀ gPlus h₀ hPlus
  let e' := hp.isCoveringMap.monodromy (.mk (q.map f.continuous)) e
  let p : UpperHalfPlane := e'.1
  have he : P p = f (stripCenterCircle ht ht' 1) := e'.2
  have hprod : hp.isCoveringMap.monodromy (.mk δ) e' = hp.toPermFiber _ (g₀*gPlus) e' := hq
  let b := φ ∘ (slitDiskInverse ∘ joukowski kappa)
  have hb : DifferentiableOn ℂ b (radialAnnulus 17) := hd.comp normalized_embedding.1
    (normalized_embedding_mapsTo_cut ht ht')
  have hbX : MapsTo b (radialAnnulus 17) X := hm.comp (normalized_embedding_mapsTo_cut ht ht')
  have hPmem (z : UpperHalfPlane) : Q z ∈ X := hQ z ▸ (P z).2
  have hsub : (fun z : UpperHalfPlane ↦ (⟨Q z,hPmem z⟩ : X)) = P := funext fun z ↦ Subtype.ext (hQ z)
  have hcov : IsCoveringMapOn (fun z : UpperHalfPlane ↦ Q z) X :=
    IsCoveringMapOn.of_isCoveringMap_subtype hX hPmem (hsub ▸ hp.isCoveringMap)
  have h17 : (1:ℝ) < 17 := by norm_num
  have hL := Real.log_pos h17
  let S := logStrip (Real.log 17)
  let z₀ : S := ⟨⟨Real.log 17/2,0⟩, by
    change 0 < Real.log 17/2 ∧ Real.log 17/2 < Real.log 17
    constructor <;> linarith⟩
  have hseg (u : unitInterval) : logCenterSegment (Real.log 17) 0 u ∈ S := by
    change 0 < Real.log 17/2 ∧ Real.log 17/2 < Real.log 17
    constructor <;> linarith
  have hat (u : unitInterval) : b (Complex.exp (logCenterSegment (Real.log 17) 0 u)) = (δ u : ℂ) := by
    change φ (slitDiskInverse (joukowski kappa _)) = φ ((γ u : cutDomain t):ℂ)
    rw [show (γ u : ℂ) = _ from stripCenterCircle_positiveLoop ht ht' u]
  have hb₀ : Q p = b (Complex.exp z₀) := by
    have hz : logCenterSegment (Real.log 17) 0 0 = (z₀ : ℂ) := by simp [z₀,logCenterSegment]
    rw [← hz, hat, δ.source, hQ, he]
  obtain ⟨F,hF,hFm,hF₀,hFQ⟩ := exists_strip_holomorphicLift h17 hcov hder hb hbX z₀ p hb₀
  let δ' := δ.cast he he
  apply logStrip_trace_length_le_of_monodromy h17 0 hF hFm hp.isCoveringMap p hF₀.symm δ' _ g
  · calc
      g • p = (g₀*gPlus) • p := hg p
      _ = (hp.isCoveringMap.monodromy (.mk δ) e' : UpperHalfPlane) := by rw [hprod]; rfl
      _ = (hp.isCoveringMap.monodromy (.mk δ') ⟨p,rfl⟩ : UpperHalfPlane) :=
        (cast_monodromy_coe hp.isCoveringMap he δ).symm
  · intro u
    apply Subtype.ext
    change (P (liftCenterSegment hL 0 hF.continuousOn hFm u) : ℂ) = (δ u : ℂ)
    rw [← hQ]; exact (hFQ _ (hseg u)).trans (hat u)

open Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups Manifold
open BelgianChocolate.FirstAnnulusPaths BelgianChocolate.ModularLambdaRatio

/-- For the actual modular lambda covering, verify the two marked labels at a
single starting lift. Any integral representative of their product then obeys
the sharp strip-center trace bound. -/
theorem r17_lambda_trace_le_of_marked_labels {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (cutDomain t)) (hm : MapsTo φ (cutDomain t) ({0,1}ᶜ : Set ℂ))
    (e : lambdaPunctured ⁻¹' {cutCompetitor φ hd hm (basepoint ht)}) (g₀ gPlus : gammaTwoProjective)
    (h₀ : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((gammaZero ht ht').map (cutCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ g₀ e)
    (hPlus : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((gammaPlus ht ht').map (cutCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ gPlus e)
    (g : SL(2,ℤ)) (hg : sl2zToPSL2R g = ((g₀*gPlus : gammaTwoProjective) : PSL(2,ℝ))) :
    2*Real.arcosh (|(((g : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ):ℝ)|/2) ≤ 2*Real.pi^2/Real.log 17 := by
  let A := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g
  have ha (p : UpperHalfPlane) : A • p = (g₀*gPlus) • p := by
    change A • p = (((g₀*gPlus : gammaTwoProjective):PSL(2,ℝ))) • p
    rw [← hg, sl2zToPSL2R_apply, UpperHalfPlane.pslMk_smul]
  have hdiff : DifferentiableOn ℂ (lambdaRatio ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp lambdaRatio_mdifferentiable
  have hl := r17_trace_le_of_marked_labels (X := ({0,1}ᶜ : Set ℂ))
    (Q := lambdaRatio ∘ ofComplex) (isOpen_compl_iff.mpr ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed)
    lambdaPunctured_quotientCovering (fun z ↦ by simp [lambdaPunctured])
    (fun z ↦ ⟨hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
      lambdaRatio_deriv_ne_zero z⟩) ht ht' hd hm e g₀ gPlus h₀ hPlus A ha
  simpa [A, Matrix.trace_fin_two] using hl

open Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups Manifold
open BelgianChocolate.FirstAnnulusPaths BelgianChocolate.ModularLambdaRatio

/-- The actual level-two matrix, interpreted as a deck transformation of lambda. -/
def congruenceLabel (M : SL(2,ℤ)) (hM : M ∈ CongruenceSubgroup.Gamma 2) : gammaTwoProjective :=
  ⟨sl2zToPSL2R M,M,hM,rfl⟩

private theorem zeroGenerator_level_two : zeroGenerator ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  norm_num [zeroGenerator, Matrix.cons_val_zero, Matrix.cons_val_one]
  decide

private theorem oneGenerator_level_two : oneGenerator ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  norm_num [oneGenerator, Matrix.cons_val_zero, Matrix.cons_val_one]
  decide

private theorem conjugatedOne_level_two (M : SL(2,ℤ)) (hM : M ∈ CongruenceSubgroup.Gamma 2) :
    M * oneGenerator * M⁻¹ ∈ CongruenceSubgroup.Gamma 2 :=
  (CongruenceSubgroup.Gamma 2).mul_mem ((CongruenceSubgroup.Gamma 2).mul_mem hM oneGenerator_level_two)
    ((CongruenceSubgroup.Gamma 2).inv_mem hM)

/-- The projective label represented by the specified positive zero generator. -/
def zeroDeckLabel : gammaTwoProjective := congruenceLabel zeroGenerator zeroGenerator_level_two

/-- The projective label represented by a level-two conjugate of the positive one generator. -/
def conjugateOneDeckLabel (M : SL(2,ℤ)) (hM : M ∈ CongruenceSubgroup.Gamma 2) :
    gammaTwoProjective := congruenceLabel (M*oneGenerator*M⁻¹) (conjugatedOne_level_two M hM)

/-- The two source peripheral labels are the remaining geometric hypotheses
for this first-annulus normalization. In particular, the trace bound is derived. -/
theorem r17_lambda_normalization_of_peripheral_labels {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (cutDomain t)) (hm : MapsTo φ (cutDomain t) ({0,1}ᶜ : Set ℂ))
    (e : lambdaPunctured ⁻¹' {cutCompetitor φ hd hm (basepoint ht)})
    (M : SL(2,ℤ)) (hM : M ∈ CongruenceSubgroup.Gamma 2) (h₀ : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((gammaZero ht ht').map (cutCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ zeroDeckLabel e)
    (hPlus : lambdaPunctured_isCoveringMap.monodromy
      (.mk ((gammaPlus ht ht').map (cutCompetitor φ hd hm).continuous)) e =
      lambdaPunctured_quotientCovering.toPermFiber _ (conjugateOneDeckLabel M hM) e) :
    (M 1 1)^2 = 1 ∧ ∃ k : ℤ, translate k * zeroGenerator * (translate k)⁻¹ = zeroGenerator ∧
      translate k * (M*oneGenerator*M⁻¹) * (translate k)⁻¹ = oneGenerator := by
  have hrep : sl2zToPSL2R (zeroGenerator*M*oneGenerator*M⁻¹) = ((zeroDeckLabel *
        conjugateOneDeckLabel M hM : gammaTwoProjective) : PSL(2,ℝ)) := by
    change _ = sl2zToPSL2R zeroGenerator * sl2zToPSL2R (M*oneGenerator*M⁻¹)
    simp only [map_mul, mul_assoc]
  have hb := r17_lambda_trace_le_of_marked_labels ht ht' hd hm e _ _ h₀ hPlus _ hrep
  obtain ⟨_,h01,_,h11⟩ := CongruenceSubgroup.Gamma_mem.mp hM
  have ho : 2 ∣ M 1 1 - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [h11,sub_self])
  have he : 2 ∣ M 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h01
  have hodd : Odd (M 1 1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  have heven : Even (M 0 1) := by obtain ⟨k,hk⟩ := he; exact ⟨k,by omega⟩
  refine ⟨bottomRight_sq_eq_one_of_trace_bound M hodd ?_, exists_normalization_of_length_bound M hodd heven hb⟩
  exact_mod_cast BelgianChocolate.AnnulusLengthArithmetic.abs_trace_lt_thirty_four hb

end BelgianChocolate.FirstAnnulus
