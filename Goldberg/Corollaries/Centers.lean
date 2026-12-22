import Goldberg.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! Section 2.1. Disk coordinates, divisors and the minimum over centers. -/
noncomputable section
namespace Goldberg
open Complex Set Filter Metric
open scoped Classical ComplexConjugate Topology

/-- The multiplicities of the zero and the one-points are respectively 1 and 2. -/
def OneTwo (f : ℂ → ℂ) : Prop := ∃ a b s, Triple (swap f) a b s


open DefinitionReview

/-- Agreement with the paper's first-nonzero-derivative multiplicities. -/
theorem oneTwo_iff {f : ℂ → ℂ} :
    OneTwo f ↔ DifferentiableOn ℂ f disk ∧ Total f 0 1 ∧ Total f 1 2 := by
  constructor
  · rintro ⟨a,b,s,ht⟩
    have hd : Data f {s} {a,b} := by simpa using Data.reverse ht
    exact ⟨hd.holo,(zeros_iff hd.holo).mpr ⟨_,hd.zeros,by simp⟩,
      (ones_iff hd.holo).mpr ⟨_,hd.ones,by simp⟩⟩
  · rintro ⟨hd,h₀,h₁⟩
    obtain ⟨A,hA,ha⟩ := (zeros_iff hd).mp h₀
    obtain ⟨B,hB,hb⟩ := (ones_iff hd).mp h₁
    obtain ⟨s,rfl⟩ := Multiset.card_eq_one.mp ha
    obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp hb
    exact ⟨a,b,s,Data.reverse ⟨hd,hA,hB⟩⟩

/-- The disk automorphism sending w to zero. -/
def center (w z : ℂ) : ℂ := (z-w)/(1-conj w*z)

def centeredRadius (f : ℂ → ℂ) (w : ℂ) : ℝ := radius (f ∘ center (-w))

/-- The curvature -1 conversion, written as twice the inverse hyperbolic tangent. -/
def hyperbolic (r : ℝ) : ℝ := 2 * Real.artanh r

variable {w z a b s : ℂ} {f g h : ℂ → ℂ}

private theorem denominator_gap (b w : ℂ) :
    normSq (1 - conj b * w) - normSq (w - b) =
      (1 - normSq b) * (1 - normSq w) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im]
  ring

private theorem denom_larger {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ < 1) :
    ‖w - b‖ < ‖1 - conj b * w‖ := by
  have h (v : ℂ) (hv : ‖v‖ < 1) : 0 < 1 - normSq v := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_lt_sq' (by linarith [norm_nonneg v] : -(1:ℝ) < ‖v‖) hv]
  have hh := denominator_gap b w
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hh
  nlinarith [mul_pos (h b hb) (h w hw), norm_nonneg (w-b), norm_nonneg (1-conj b*w)]

theorem disk_neg (hw : w ∈ disk) : -w ∈ disk := by simpa using hw

theorem center_maps (hw : w ∈ disk) : MapsTo (center w) disk disk := by
  intro z hz
  have hl := denom_larger (mem_disk.mp hw) (mem_disk.mp hz)
  rw [mem_disk, center, norm_div, div_lt_one ((norm_nonneg _).trans_lt hl)]
  exact hl

theorem center_denom_ne (hw : ‖w‖ ≤ 1) (hz : z ∈ disk) : 1-conj w*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have e := congrArg norm he
  rw [norm_one,norm_mul,RCLike.norm_conj] at e
  exact (mem_disk.mp hz).not_ge (e.trans_le (mul_le_of_le_one_left (norm_nonneg _) hw))

theorem center_inv (hw : w ∈ disk) (hz : z ∈ disk) :
    center (-w) (center w z) = z := by
  have h₁ := center_denom_ne (mem_disk.mp hw).le hz
  have h₂ := center_denom_ne (mem_disk.mp (disk_neg hw)).le (center_maps hw hz)
  have he : center w z * (1-conj w*z) = z-w := div_mul_cancel₀ _ h₁
  rw [center,div_eq_iff h₂,map_neg]
  linear_combination he

private theorem center_analytic (hw : w ∈ disk) (hz : z ∈ disk) :
    AnalyticAt ℂ (center w) z := by
  have h₁ : AnalyticAt ℂ (fun x : ℂ => x-w) z :=
    analyticAt_id.sub (analyticAt_const (v := w))
  have h₂ : AnalyticAt ℂ (fun x : ℂ => 1-conj w*x) z :=
    (analyticAt_const (v := (1:ℂ))).sub ((analyticAt_const (v := conj w)).mul analyticAt_id)
  exact h₁.div h₂ (center_denom_ne (mem_disk.mp hw).le hz)

private theorem center_regular (hw : w ∈ disk) (hz : z ∈ disk) :
    deriv (center w) z ≠ 0 := by
  have he : center (-w) ∘ center w =ᶠ[𝓝 z] id :=
    eventually_of_mem (disk_open.mem_nhds hz) fun _ hx => center_inv hw hx
  have hd := he.deriv_eq
  rw [deriv_comp z (center_analytic (disk_neg hw) (center_maps hw hz)).differentiableAt
    (center_analytic hw hz).differentiableAt,deriv_id] at hd
  exact right_ne_zero_of_mul (hd.trans_ne one_ne_zero)

private theorem Zeros.changeCenter {A : Multiset ℂ} (hd : Zeros f A) (hw : w ∈ disk)
    (he : EqOn g (f ∘ center (-w)) disk) : Zeros g (A.map (center w)) := by
  constructor
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact center_maps hw (hd.inside x hx)
  · intro z hz
    have e : g =ᶠ[𝓝 z] f ∘ center (-w) :=
      eventually_of_mem (disk_open.mem_nhds hz) fun _ hx => he hx
    have count : (A.map (center w)).count z = A.count (center (-w) z) := by
      rw [Multiset.count_map,Multiset.count,Multiset.countP_eq_card_filter]
      apply congrArg Multiset.card
      apply Multiset.filter_congr
      intro x hx
      constructor
      · intro hzx
        rw [hzx,center_inv hw (hd.inside x hx)]
      · intro hzx
        rw [← hzx]
        simpa using (center_inv (disk_neg hw) hz).symm
    rw [analyticOrderAt_congr e,analyticOrderAt_comp_of_deriv_ne_zero
      (center_analytic (disk_neg hw) hz) (center_regular (disk_neg hw) hz),count]
    exact hd.order _ (center_maps (disk_neg hw) hz)

theorem Triple.changeCenter (hd : Triple f a b s) (hw : w ∈ disk)
    (he : EqOn g (f ∘ center (-w)) disk) :
    Triple g (center w a) (center w b) (center w s) := by
  have hdif : DifferentiableOn ℂ (center (-w)) disk :=
    fun _ hz => (center_analytic (disk_neg hw) hz).differentiableAt.differentiableWithinAt
  have he' : EqOn (swap g) (swap f ∘ center (-w)) disk :=
    fun _ hx => congrArg (fun x : ℂ => 1-x) (he hx)
  refine ⟨((Data.holo hd).comp hdif (center_maps (disk_neg hw))).congr he,?_,?_⟩
  · simpa using (Data.zeros hd).changeCenter hw he
  · simpa using (Data.ones hd).changeCenter hw he'

theorem OneTwo.changeCenter (hf : OneTwo f) (hw : w ∈ disk) :
    OneTwo (f ∘ center (-w)) := by
  obtain ⟨a,b,s,ht⟩ := hf
  exact ⟨_,_,_,ht.changeCenter hw (fun _ _ => rfl)⟩

theorem centeredRadius_eq (ht : Triple (swap f) a b s) (hw : w ∈ disk) :
    centeredRadius f w = max (max ‖center w a‖ ‖center w b‖) ‖center w s‖ := by
  rw [centeredRadius,← radius_swap]
  exact (ht.changeCenter (g := swap (f ∘ center (-w))) hw fun _ _ => rfl).radius_eq

@[simp] theorem centeredRadius_zero (f : ℂ → ℂ) : centeredRadius f 0 = radius f := by
  simp [centeredRadius, show center 0 = id by ext1; simp [center]]

theorem OneTwo.lt_one (hf : OneTwo f) : radius f < 1 := by
  obtain ⟨a,b,s,ht⟩ := hf
  rw [← radius_swap,ht.radius_eq]
  exact max_lt (max_lt (mem_disk.mp ht.at_a.1) (mem_disk.mp ht.at_b.1)) (mem_disk.mp ht.at_s.1)


/-- The modulus in the new coordinates is exactly the pseudohyperbolic distance. -/
theorem center_norm_eq (w z : ℂ) : ‖center w z‖ = delta w z := by
  rw [center,delta,norm_div,norm_div,norm_sub_rev]

theorem OneTwo.max_distance (hf : OneTwo f) (hw : w ∈ disk) :
    IsGreatest ((fun z => delta w z) '' marked f) (centeredRadius f w) := by
  obtain ⟨a,b,s,ht⟩ := hf
  rw [centeredRadius_eq ht hw,center_norm_eq,center_norm_eq,center_norm_eq,← marked_swap f]
  have ma : a ∈ marked (swap f) := ht.marked.mpr (Or.inl rfl)
  have mb : b ∈ marked (swap f) := ht.marked.mpr (Or.inr (Or.inl rfl))
  have ms : s ∈ marked (swap f) := ht.marked.mpr (Or.inr (Or.inr rfl))
  constructor
  · rcases le_total (max (delta w a) (delta w b)) (delta w s) with e|e
    · exact ⟨s,ms,(max_eq_right e).symm⟩
    rw [max_eq_left e]
    rcases le_total (delta w a) (delta w b) with q|q
    · exact ⟨b,mb,(max_eq_right q).symm⟩
    · exact ⟨a,ma,(max_eq_left q).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    rcases ht.marked.mp hz with rfl|rfl|rfl
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _

private theorem cont_center_norm (hz : z ∈ disk) :
    ContinuousOn (fun w => ‖center w z‖) (closedBall 0 1) := by
  have h₁ : Continuous (fun w : ℂ => z-w) := by fun_prop
  have h₂ : Continuous (fun w : ℂ => 1-conj w*z) := by fun_prop
  exact (h₁.continuousOn.div h₂.continuousOn (fun _ hw =>
    center_denom_ne (mem_closedBall_zero_iff.mp hw) hz)).norm

private theorem boundary_norm (hz : z ∈ disk) (hw : ‖w‖ = 1) : ‖center w z‖ = 1 := by
  have he := denominator_gap w z
  simp only [Complex.normSq_eq_norm_sq,hw,one_pow,sub_self,zero_mul] at he
  rw [center,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (center_denom_ne hw.le hz))]
  nlinarith [norm_nonneg (z-w),norm_nonneg (1-conj w*z)]

/-- A minimizing center exists in the open disk. On its boundary every distance is 1. -/
theorem OneTwo.min_center (hf : OneTwo f) :
    ∃ w ∈ disk, ∀ v ∈ disk, centeredRadius f w ≤ centeredRadius f v := by
  obtain ⟨a,b,s,ht⟩ := hf
  let F := fun w => max (max ‖center w a‖ ‖center w b‖) ‖center w s‖
  have hc : ContinuousOn F (closedBall 0 1) :=
    ((cont_center_norm ht.at_a.1).sup (cont_center_norm ht.at_b.1)).sup
      (cont_center_norm ht.at_s.1)
  have h0 : (0 : ℂ) ∈ disk := by simp
  have sub : disk ⊆ closedBall 0 1 := ball_subset_closedBall
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0,sub h0⟩ hc
  have hi : w ∈ disk := by
    apply mem_disk.mpr
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw) ?_
    intro he
    have hle : F w ≤ F 0 := hm (sub h0)
    have e : F 0 < 1 := by
      rw [show F 0 = centeredRadius f 0 from (centeredRadius_eq ht h0).symm,centeredRadius_zero]
      exact OneTwo.lt_one ⟨a,b,s,ht⟩
    have hlt : ‖center w s‖ < 1 := (le_max_right _ _).trans_lt (hle.trans_lt e)
    exact hlt.ne (boundary_norm ht.at_s.1 he)
  refine ⟨w,hi,fun v hv => ?_⟩
  rw [centeredRadius_eq ht hi,centeredRadius_eq ht hv]
  exact hm (sub hv)

def leastRadius (f : ℂ → ℂ) : ℝ := sInf (centeredRadius f '' disk)

theorem OneTwo.least (hf : OneTwo f) :
    IsLeast (centeredRadius f '' disk) (leastRadius f) := by
  obtain ⟨w,hw,hm⟩ := hf.min_center
  have hl : IsLeast (centeredRadius f '' disk) (centeredRadius f w) :=
    ⟨⟨w,hw,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact hm v hv⟩
  rwa [leastRadius,hl.csInf_eq]

theorem hyperbolic_strict : StrictMonoOn hyperbolic (Ico 0 1) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ hxy
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_artanh ⟨by linarith,hx'⟩ ⟨by linarith,hy'⟩ hxy) (by norm_num : (0:ℝ) < 2)

theorem OneTwo.centered_bounds (hf : OneTwo f) (hw : w ∈ disk) :
    μ₂ ≤ centeredRadius f w ∧ centeredRadius f w < 1 := by
  have hg := hf.changeCenter hw
  refine ⟨?_,hg.lt_one⟩
  obtain ⟨a,b,s,ht⟩ := hg
  simpa only [Direct.value,radius_swap,centeredRadius] using Direct.lower ht.admissible

theorem OneTwo.bounds (hf : OneTwo f) : μ₂ ≤ leastRadius f ∧ leastRadius f < 1 := by
  obtain ⟨w,hw,he⟩ := hf.least.1
  rw [← he]
  exact hf.centered_bounds hw

theorem Triple.rotation {a b s : ℂ} (ht : Triple g a b s) (hh : Canonical μ₂ h)
    (hr : radius g = μ₂) : Rotated g h := by
  rcases (Direct.orbit hh g).mp ⟨ht.admissible,hr.trans Direct.value.symm⟩ with he | he
  · exact he
  · obtain ⟨u,hu,he⟩ := he
    have bad := congrArg Multiset.card
      ((Data.reverse ht).unique (Data.rotate hh.data hu he)).1
    simp at bad

/-- In the standard coordinates for Aut(D), the optimal center is w. -/
def ComplementOrbit (f h : ℂ → ℂ) (w : ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z => 1 - h (u * center w z)) disk

theorem optimal_center_iff (hh : Canonical μ₂ h) (hw : w ∈ disk) :
    OneTwo f ∧ centeredRadius f w = μ₂ ↔ ComplementOrbit f h w := by
  constructor
  · rintro ⟨hf,hr⟩
    obtain ⟨a,b,s,ht⟩ := hf.changeCenter hw
    obtain ⟨u,hu,he⟩ := ht.rotation hh ((radius_swap _).trans hr)
    refine ⟨u,hu,fun z hz => ?_⟩
    have hz' := he (center_maps hw hz)
    change 1 - f (center (-w) (center w z)) = h (u * center w z) at hz'
    rw [center_inv hw hz] at hz'
    linear_combination -hz'
  · rintro ⟨u,hu,he⟩
    have rot : EqOn (swap (f ∘ center (-w))) (fun z => h (u*z)) disk := by
      intro z hz
      have e := he (center_maps (disk_neg hw) hz)
      have inv : center w (center (-w) z) = z := by simpa using center_inv (disk_neg hw) hz
      change f (center (-w) z) = 1 - h (u * center w (center (-w) z)) at e
      simp [swap,e,inv]
    have hd := Data.rotate hh.data hu rot
    have ht : Triple (swap (f ∘ center (-w))) (u⁻¹ * -(μ₂ : ℂ)) (u⁻¹ * -(μ₂ : ℂ))
        (u⁻¹ * (μ₂ : ℂ)) := by simpa [Triple] using hd
    have hb : EqOn (swap f) (swap (f ∘ center (-w)) ∘ center (- -w)) disk := by
      intro z hz
      simp [swap,center_inv hw hz]
    exact ⟨⟨_,_,_,ht.changeCenter (disk_neg hw) hb⟩,
      (radius_swap _).symm.trans ((Rotated.radius ⟨u,hu,rot⟩).trans hh.radius_eq)⟩

theorem OneTwo.canonical (hh : Canonical μ₂ h) : OneTwo (swap h) := by
  rw [OneTwo,swap_swap]
  exact ⟨_,_,_,hh.data⟩

theorem least_canonical (hh : Canonical μ₂ h) : leastRadius (swap h) = μ₂ := by
  have hf := OneTwo.canonical hh
  exact le_antisymm ((hf.least.2 ⟨0,by simp,rfl⟩).trans_eq
    ((centeredRadius_zero _).trans ((radius_swap _).trans hh.radius_eq))) hf.bounds.1

theorem OneTwo.hyp_bound (hf : OneTwo f) : hyperbolic μ₂ ≤ hyperbolic (leastRadius f) := by
  obtain ⟨_,hh⟩ := canonical_μ₂
  exact hyperbolic_strict.monotoneOn ⟨hh.pos.le,hh.lt_one⟩
    ⟨hh.pos.le.trans hf.bounds.1,hf.bounds.2⟩ hf.bounds.1

/-- Corollary 2.1. The minimum and the full orbit of extremal functions. -/
theorem corollary_2_1 :
    IsLeast {r | ∃ f, OneTwo f ∧ hyperbolic (leastRadius f) = r} (hyperbolic μ₂) ∧
    ∀ h, Canonical μ₂ h → ∀ f, OneTwo f ∧ hyperbolic (leastRadius f) = hyperbolic μ₂ ↔
      ∃ w ∈ disk, ComplementOrbit f h w := by
  obtain ⟨h,hh⟩ := canonical_μ₂
  constructor
  · refine ⟨⟨swap h,OneTwo.canonical hh,congrArg _ (least_canonical hh)⟩,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact hf.hyp_bound
  intro h hh f
  constructor
  · rintro ⟨hf,hr⟩
    obtain ⟨w,hw,he⟩ := hf.least.1
    exact ⟨w,hw,(optimal_center_iff hh hw).mp ⟨hf,he.trans (hyperbolic_strict.injOn
      ⟨hh.pos.le.trans hf.bounds.1,hf.bounds.2⟩ ⟨hh.pos.le,hh.lt_one⟩ hr)⟩⟩
  · rintro ⟨w,hw,he⟩
    obtain ⟨hf,hr⟩ := (optimal_center_iff hh hw).mpr he
    exact ⟨hf,congrArg _ (le_antisymm ((hf.least.2 ⟨w,hw,rfl⟩).trans_eq hr) hf.bounds.1)⟩

end Goldberg
