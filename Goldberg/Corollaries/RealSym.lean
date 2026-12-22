import Goldberg.Corollaries.Centers

/-! Section 2.2. Reflection preserves the analytic orders. Symmetry then fixes
the angle of a centered extremal up to a sign. -/
noncomputable section
namespace Goldberg
open Complex Set Filter
open scoped Classical ComplexConjugate Topology

def RealSymmetric (f : ℂ → ℂ) : Prop := ∀ z ∈ disk, f (conj z) = conj (f z)

private def mirror (f : ℂ → ℂ) (z : ℂ) : ℂ := conj (f (conj z))

variable {z u : ℂ} {f h : ℂ → ℂ}

private theorem disk_conj (hz : z ∈ disk) : conj z ∈ disk := by simpa using hz


private def defect (r : ℝ) (w z : ℂ) : ℝ :=
  normSq (z-w) - r^2 * normSq (1-conj w*z)

private theorem defect_iff {r : ℝ} (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ disk) (hz : z ∈ disk) :
    defect r w z ≤ 0 ↔ ‖center w z‖ ≤ r := by
  have hp := norm_pos_iff.mpr (center_denom_ne (mem_disk.mp hw).le hz)
  rw [defect,sub_nonpos,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      ← mul_pow,sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hp.le),center,norm_div,div_le_iff₀ hp]

/-- Reflection of the marks permits a real minimizing center. In disk coordinates
the quadratic inequalities for z and its conjugate can simply be added. -/
theorem RealSymmetric.real_center (hs : RealSymmetric f) (hf : OneTwo f) :
    ∃ x : ℝ, (x:ℂ) ∈ disk ∧ centeredRadius f x = leastRadius f := by
  obtain ⟨w,hw,he⟩ := hf.least.1
  have hx : (w.re:ℂ) ∈ disk := by
    rw [mem_disk,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_re_le_norm w).trans_lt (mem_disk.mp hw)
  let r := leastRadius f
  have hp : 0 ≤ r := (radius_nonneg _).trans_eq he
  have hr : r < 1 := hf.bounds.2
  have bound {p : ℂ} (h : p ∈ marked f) : defect r w p ≤ 0 := by
    rw [defect_iff hp hw h.1,center_norm_eq]
    exact ((hf.max_distance hw).2 ⟨p,h,rfl⟩).trans_eq he
  refine ⟨w.re,hx,le_antisymm ?_ (hf.least.2 ⟨_,hx,rfl⟩)⟩
  obtain ⟨z,hz,ez⟩ := (hf.max_distance hx).1
  have hc : conj z ∈ marked f := by
    refine ⟨disk_conj hz.1,?_⟩
    rw [hs z hz.1]
    rcases hz.2 with h|h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  have iden : defect r w z + defect r w (conj z) =
      2 * defect r w.re z + 2 * w.im^2 * (1 - r^2 * normSq z) := by
    simp [defect,Complex.normSq_apply]
    ring
  have hnn : 0 ≤ 1 - r^2 * normSq z := by
    rw [Complex.normSq_eq_norm_sq,← mul_pow]
    have hl := (mul_le_of_le_one_left (norm_nonneg z) hr.le).trans (mem_disk.mp hz.1).le
    nlinarith [mul_nonneg hp (norm_nonneg z)]
  change delta w.re z = _ at ez
  rw [← ez,← center_norm_eq,← defect_iff hp hx hz.1]
  linarith [bound hz,bound hc,mul_nonneg (sq_nonneg w.im) hnn]

theorem RealSymmetric.normalize (hs : RealSymmetric f) (hf : OneTwo f) :
    ∃ x : ℝ, (x:ℂ) ∈ disk ∧ RealSymmetric (f ∘ center (-(x:ℂ))) ∧
      OneTwo (f ∘ center (-(x:ℂ))) ∧ radius (f ∘ center (-(x:ℂ))) = leastRadius f := by
  obtain ⟨x,hx,he⟩ := hs.real_center hf
  refine ⟨x,hx,?_,hf.changeCenter hx,he⟩
  intro z hz
  simp only [Function.comp_apply,← hs _ (center_maps (disk_neg hx) hz)]
  simp [center]

private theorem analytic_mirror (ha : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (mirror f) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually ha.eventually_analyticAt] with v hv
  have e := hv.differentiableAt.conj_conj
  rw [show conj (conj v) = v by simp] at e
  exact e

private theorem Zeros.mirror_order {A : Multiset ℂ} (hA : Zeros f A)
    (hf : DifferentiableOn ℂ f disk) (hfix : A.map conj = A) : Zeros (mirror f) A := by
  refine ⟨hA.inside,?_⟩
  intro z hz
  have ha := hf.analyticAt (disk_open.mem_nhds (disk_conj hz))
  have he := hA.order _ (disk_conj hz)
  have hc := Multiset.count_map_eq_count' conj A (starRingEnd ℂ).injective z
  rw [hfix] at hc
  rw [hc] at he
  obtain ⟨g,hg,hn,heq⟩ := ha.analyticOrderAt_eq_natCast.mp he
  apply (analytic_mirror ha).analyticOrderAt_eq_natCast.mpr
  refine ⟨mirror g,analytic_mirror hg,by simpa [mirror] using hn,?_⟩
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually heq] with v hv
  simpa [mirror,smul_eq_mul] using congrArg (starRingEnd ℂ) hv

/-- Reality of the covering follows from reflection and the equality classification.
The unique one-point removes the remaining rotation. -/
theorem Canonical.real (hh : Canonical μ₂ h) : RealSymmetric h := by
  have hd := hh.data
  have hf := Data.holo hd
  have hs : swap (mirror h) = mirror (swap h) := by ext1; simp [mirror,swap]
  have ht : Triple (mirror h) (-(μ₂:ℂ)) (-(μ₂:ℂ)) (μ₂:ℂ) := by
    refine ⟨fun z hz => (analytic_mirror (hf.analyticAt
      (disk_open.mem_nhds (disk_conj hz)))).differentiableAt.differentiableWithinAt,
      (Data.zeros hd).mirror_order hf (by simp),?_⟩
    rw [hs]
    exact (Data.ones hd).mirror_order (swap_holo hf) (by simp)
  have hr : radius (mirror h) = μ₂ := ht.radius_eq.trans (hd.radius_eq.symm.trans hh.radius_eq)
  obtain ⟨u,hu,he⟩ := ht.rotation hh hr
  have hm : u * (μ₂:ℂ) = (μ₂:ℂ) := hh.unique_one _
    (by simp [hu,abs_of_pos hh.pos,hh.lt_one]) ((he ht.at_s.1).symm.trans ht.at_s.2)
  have hu1 : u = 1 := mul_right_cancel₀ (show (μ₂:ℂ) ≠ 0 by exact_mod_cast hh.pos.ne')
    (hm.trans (one_mul _).symm)
  intro z hz
  simpa [mirror,hu1] using (he (disk_conj hz)).symm

theorem RealSymmetric.swap (hr : RealSymmetric f) : RealSymmetric (Goldberg.swap f) := by
  intro z hz
  simp [Goldberg.swap,hr z hz]

private theorem signs (hh : Canonical μ₂ h) (hs : RealSymmetric f) (hu : ‖u‖ = 1)
    (he : EqOn f (fun z => 1-h (u*z)) disk) : u = 1 ∨ u = -1 := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  let x := u⁻¹ * (μ₂:ℂ)
  have hx : x ∈ disk := by simp [x,hu,abs_of_pos hh.pos,hh.lt_one]
  have ex : u*x = (μ₂:ℂ) := mul_inv_cancel_left₀ hn _
  have hz : f x = 0 := by rw [he hx]; simp [ex,hh.data.at_s.2]
  have hz' : f (conj x) = 0 := by rw [hs x hx,hz,map_zero]
  rw [he (disk_conj hx)] at hz'
  have ey := hh.unique_one (u * conj x) (by simpa [hu] using hx) (sub_eq_zero.mp hz').symm
  have hc : conj u = u := by
    have hxn : conj x ≠ 0 := by
      have h0 : x ≠ 0 := right_ne_zero_of_mul (ex.trans_ne (by exact_mod_cast hh.pos.ne'))
      simpa using h0
    apply mul_right_cancel₀ hxn
    rw [← map_mul,ex,Complex.conj_ofReal,ey]
  apply sq_eq_one_iff.mp
  simpa [hc,hu,pow_two] using Complex.mul_conj' u

/-- Corollary 2.2. Among symmetric functions the minimum stays the same.
For the center 0 there are precisely two choices. -/
theorem corollary_2_2 :
    IsLeast {r | ∃ f, RealSymmetric f ∧ OneTwo f ∧ hyperbolic (leastRadius f) = r}
      (hyperbolic μ₂) ∧
    ∀ h, Canonical μ₂ h → ∀ f, RealSymmetric f ∧ OneTwo f ∧ radius f = μ₂ ↔
      EqOn f (fun z => 1-h z) disk ∨ EqOn f (fun z => 1-h (-z)) disk := by
  obtain ⟨h,hh⟩ := canonical_μ₂
  constructor
  · refine ⟨⟨swap h,hh.real.swap,OneTwo.canonical hh,congrArg _ (least_canonical hh)⟩,?_⟩
    rintro _ ⟨f,hs,hf,rfl⟩
    obtain ⟨x,_,_,hg,he⟩ := hs.normalize hf
    have hb := hg.centered_bounds (w := 0) (by simp)
    rw [centeredRadius_zero,he] at hb
    exact hyperbolic_strict.monotoneOn ⟨hh.pos.le,hh.lt_one⟩
      ⟨hh.pos.le.trans hb.1,hb.2⟩ hb.1
  intro h hh f
  have h0 : (0:ℂ) ∈ disk := by simp
  constructor
  · rintro ⟨hs,hf,hr⟩
    obtain ⟨u,hu,he⟩ := (optimal_center_iff hh h0).mp ⟨hf,(centeredRadius_zero f).trans hr⟩
    have e : EqOn f (fun z => 1-h (u*z)) disk := by simpa [center] using he
    rcases signs hh hs hu e with rfl | rfl
    · exact .inl (by simpa using e)
    · exact .inr (by simpa using e)
  · intro he
    have ho : ComplementOrbit f h 0 := by
      rcases he with he|he
      · exact ⟨1,norm_one,by simpa [center] using he⟩
      · exact ⟨-1,by simp,by simpa [center] using he⟩
    obtain ⟨hf,hr⟩ := (optimal_center_iff hh h0).mpr ho
    refine ⟨?_,hf,(centeredRadius_zero f).symm.trans hr⟩
    intro z hz
    rcases he with he | he
    · rw [he (disk_conj hz), he hz]
      simp [hh.real z hz]
    · rw [he (disk_conj hz), he hz]
      simp [← hh.real (-z) (disk_neg hz)]

end Goldberg
