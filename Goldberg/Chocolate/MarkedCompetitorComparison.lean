import Mathlib.Analysis.Analytic.IsolatedZeros
import Goldberg.Chocolate.ControllerFeasible
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Goldberg.Chocolate.HarmonicBoundaryComparison
import Goldberg.Chocolate.MarkedCompetitorLift

/-! Scaling the disk competitors and extending equality from the upper half-disk. -/

namespace BelgianChocolate.SourceDiskPaths

open Complex Metric Set Filter Topology BelgianChocolate.UpperHalfDisk

private theorem radialMapsTo {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hn := mem_ball_zero_iff.mp hz
  nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (norm_nonneg z)]

/-- A feasible marked disk function gives a feasible function at each larger
parameter, preserving the original reflection and the simple multiplicities. -/
theorem disk_feasible_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℂ → ℂ} (hf : MarkedCompetitor a f) (hreal : RealSymmetricOnDisk f) :
    ∃ g : ℂ → ℂ, MarkedCompetitor b g ∧ RealSymmetricOnDisk g := by
  have hb := ha.trans_le hab
  let r := a / b
  have hr : 0 < r := div_pos ha hb
  have hr₁ : r ≤ 1 := (div_le_one hb).mpr hab
  have h₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmul' : r * b = a := div_mul_cancel₀ _ hb.ne'
  have hmul : (r : ℂ) * (b : ℂ) = (a : ℂ) := by exact_mod_cast hmul'
  have hp : (r : ℂ) * ((b : ℂ) * I) = (a : ℂ) * I := by rw [← mul_assoc, hmul]
  have hm : (r : ℂ) * (-(b : ℂ) * I) = -(a : ℂ) * I := by simp only [neg_mul, mul_neg, hp]
  have hD (z : ℂ) : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (r : ℂ)
  have hs (z : ℂ) (hex : ∃ d, HasDerivAt f d ((r : ℂ) * z) ∧ d ≠ 0) :
      ∃ d, HasDerivAt (fun w : ℂ ↦ f ((r : ℂ) * w)) d z ∧ d ≠ 0 := by
    obtain ⟨d, hd, hne⟩ := hex
    exact ⟨_, hd.comp z (hD z), mul_ne_zero hne h₀⟩
  refine ⟨fun z ↦ f ((r : ℂ) * z), ?_, ?_⟩
  · refine ⟨hf.holomorphic.comp (fun z _ ↦ (hD z).differentiableAt.differentiableWithinAt)
      (radialMapsTo hr hr₁), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      apply hf.avoids
      refine ⟨mem_ball_zero_iff.mp ((radialMapsTo hr hr₁) (mem_ball_zero_iff.mpr hz.1)),
        mul_ne_zero h₀ hz.2.1, ?_, ?_⟩
      · rw [← hp]
        exact fun h ↦ hz.2.2.1 (mul_left_cancel₀ h₀ h)
      · rw [← hm]
        exact fun h ↦ hz.2.2.2 (mul_left_cancel₀ h₀ h)
    · simpa using hf.zero_value
    · rw [hp]; exact hf.plus_value
    · rw [hm]; exact hf.minus_value
    · exact hs 0 (by simpa only [mul_zero] using hf.zero_simple)
    · exact hs _ (hp.symm ▸ hf.plus_simple)
    · exact hs _ (hm.symm ▸ hf.minus_simple)
  · intro z hz
    have h := hreal ((r : ℂ) * z) (radialMapsTo hr hr₁ hz)
    simpa only [map_mul, Complex.conj_ofReal] using h

/-- Equality of holomorphic competitors on the open upper half-disk determines
them everywhere on the original unit disk. -/
theorem disk_eqOn_of_upper_halfDisk {a b : ℝ} {f g : ℂ → ℂ}
    (hf : MarkedCompetitor a f) (hg : MarkedCompetitor b g) (heq : EqOn f g domain) : EqOn f g (ball 0 1) := by
  have hd : domain ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ mem_ball_zero_iff.mpr hz.1
  have hz : (Complex.I / 2 : ℂ) ∈ domain := by constructor <;> norm_num [norm_div, Complex.div_im]
  exact (hf.holomorphic.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.holomorphic.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
    (hd hz) (Filter.mem_of_superset (domain_isOpen.mem_nhds hz) heq)

end BelgianChocolate.SourceDiskPaths

namespace BelgianChocolate.ControlWitness

open Complex Metric Set Polynomial BelgianChocolate.HarmonicComparison

noncomputable def closedLoop (δ : ℝ) (x y : ℝ[X]) : ℝ[X] := (X^2 - C (2*δ)*X + 1)*x + (X^2-1)*y

noncomputable def diskController (δ : ℝ) (x y : ℝ[X]) (z : ℂ) : ℂ :=
  let s := comparisonQuotient z
  (s^2-1)*aeval s y / aeval s (closedLoop δ x y)

/-- The two explicit holomorphic unit factors of the controller in disk coordinates. -/
noncomputable def diskUnit (c : ℂ) (p q : ℝ[X]) (z : ℂ) : ℂ := c * aeval (comparisonQuotient z) p /
    ((1-z)^2 * aeval (comparisonQuotient z) q)

private theorem disk_den_ne_zero {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1-z ≠ 0 := by
  intro e
  have h := mem_ball_zero_iff.mp hz
  rw [← sub_eq_zero.mp e] at h; simp at h

private theorem stable_eval_cayley {p : ℝ[X]} (hp : StrictlyStable p) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : aeval (comparisonQuotient z) p ≠ 0 := by
  intro e
  exact (hp.2 _ e).not_ge (comparisonQuotient_re_pos (mem_ball_zero_iff.mp hz)).le

theorem disk_unit_regular {c : ℂ} (hc : c ≠ 0) {p q : ℝ[X]}
    (hp : StrictlyStable p) (hq : StrictlyStable q) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    DifferentiableAt ℂ (diskUnit c p q) z ∧ diskUnit c p q z ≠ 0 := by
  have hden := disk_den_ne_zero hz
  have h1 : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) z := differentiableAt_const _
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := h1.sub differentiableAt_id
  have hs : DifferentiableAt ℂ comparisonQuotient z := (h1.add differentiableAt_id).div h2 hden
  have hpn := stable_eval_cayley hp hz
  have hqn := stable_eval_cayley hq hz
  have hdn := mul_ne_zero (pow_ne_zero 2 hden) hqn
  refine ⟨?_,div_ne_zero (mul_ne_zero hc hpn) hdn⟩
  have hc' : DifferentiableAt ℂ (fun _ : ℂ => c) z := differentiableAt_const _
  have hp' : DifferentiableAt ℂ (fun w : ℂ => aeval (comparisonQuotient w) p) z :=
    DifferentiableAt.comp (f := comparisonQuotient) (g := fun s : ℂ => aeval s p) z
      p.differentiableAt_aeval hs
  have hq' : DifferentiableAt ℂ (fun w : ℂ => aeval (comparisonQuotient w) q) z :=
    DifferentiableAt.comp (f := comparisonQuotient) (g := fun s : ℂ => aeval s q) z
      q.differentiableAt_aeval hs
  exact (hc'.mul hp').div ((h2.pow 2).mul hq') hdn

theorem disk_zero_factor (δ : ℝ) (x y : ℝ[X])
    (hq : StrictlyStable (closedLoop δ x y)) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    diskController δ x y z = z*diskUnit 4 y (closedLoop δ x y) z := by
  have hden := disk_den_ne_zero hz
  have hqn := stable_eval_cayley hq hz
  have e : (comparisonQuotient z)^2-1 = 4*z/(1-z)^2 := by
    unfold comparisonQuotient
    field_simp; ring
  simp only [diskController,diskUnit,e]
  field_simp [hden,hqn]

theorem disk_one_factor {δ t : ℝ} (hrel : t^2*(1+δ) = 1-δ)
    (x y : ℝ[X]) (hq : StrictlyStable (closedLoop δ x y)) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    diskController δ x y z = 1 + (z-(t:ℂ)*I)*(z+(t:ℂ)*I)*
      diskUnit (-2*(1+(δ:ℂ))) x (closedLoop δ x y) z := by
  let s := comparisonQuotient z
  let q := closedLoop δ x y
  have hden := disk_den_ne_zero hz
  have hqn : aeval s q ≠ 0 := stable_eval_cayley hq hz
  have hr : (t:ℂ)^2*(1+(δ:ℂ)) = 1-(δ:ℂ) := by exact_mod_cast hrel
  have e : (s^2-2*(δ:ℂ)*s+1)*(1-z)^2 = 2*(1+(δ:ℂ))*(z-(t:ℂ)*I)*(z+(t:ℂ)*I) := by
    dsimp [s,comparisonQuotient]
    field_simp [hden]
    linear_combination -2*hr + 2*(1+(δ:ℂ))*(t:ℂ)^2*Complex.I_sq
  have eq : aeval s q = (s^2-2*(δ:ℂ)*s+1)*aeval s x + (s^2-1)*aeval s y := by simp [q,closedLoop]
  change (s^2-1)*aeval s y/aeval s q = 1+(z-(t:ℂ)*I)*(z+(t:ℂ)*I)*((-2*(1+(δ:ℂ)))*aeval s x/((1-z)^2*aeval s q))
  field_simp [hden,hqn]
  linear_combination -(1-z)^2*eq - (aeval s x)*e

end BelgianChocolate.ControlWitness

namespace BelgianChocolate.ControlWitness

set_option backward.isDefEq.respectTransparency false

open Complex Metric Set Filter
open scoped Topology
open BelgianChocolate.SourceDiskPaths

private theorem deriv_unit_factor {v : ℂ} {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g v) (hzero : g v ≠ 0) :
    ∃ d, HasDerivAt (fun w => (w-v)*g w) d v ∧ d ≠ 0 := by
  refine ⟨g v,?_,hzero⟩
  have h : HasDerivAt (fun w : ℂ => w-v) 1 v := (hasDerivAt_id v).sub_const v
  simpa [Pi.mul_def] using h.mul hg.hasDerivAt

theorem marked_of_disk_factors {t : ℝ} (ht : 0 < t) (ht' : t < 1) (f a b : ℂ → ℂ)
    (ha : ∀ z ∈ ball (0:ℂ) 1, DifferentiableAt ℂ a z ∧ a z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) 1, DifferentiableAt ℂ b z ∧ b z ≠ 0) (hf : ∀ z ∈ ball (0:ℂ) 1, f z = z*a z)
    (hg : ∀ z ∈ ball (0:ℂ) 1, f z = 1 + (z-(t:ℂ)*I)*(z+(t:ℂ)*I)*b z) :
    MarkedCompetitor t f := by
  let u : ℂ := (t:ℂ)*I
  have hu : u ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') I_ne_zero
  have h0 : (0:ℂ) ∈ ball 0 1 := by simp
  have hp : u ∈ ball (0:ℂ) 1 := by simpa [u,Complex.norm_real,abs_of_pos ht] using ht'
  have hm : -u ∈ ball (0:ℂ) 1 := by simpa using hp
  have ef {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
      f =ᶠ[𝓝 z] (fun w => w*a w) := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun w hw => hf w hw
  have eg {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : f =ᶠ[𝓝 z] (fun w => 1 + (w-u)*(w+u)*b w) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun w hw => hg w hw
  have hdiff {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : DifferentiableAt ℂ f z :=
    (differentiableAt_id.mul (ha z hz).1).congr_of_eventuallyEq (ef hz)
  refine ⟨fun z hz => (hdiff hz).differentiableWithinAt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hz,hz0,hzp,hzm⟩ := hz
    have hball : z ∈ ball (0:ℂ) 1 := by simpa using hz
    have f0 : f z ≠ 0 := by rw [hf z hball]; exact mul_ne_zero hz0 (ha z hball).2
    have fp : z-u ≠ 0 := sub_ne_zero.mpr hzp
    have fm : z+u ≠ 0 := by
      intro h
      apply hzm
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h
    have f1 : f z ≠ 1 := by
      rw [hg z hball]
      intro e
      exact (mul_ne_zero (mul_ne_zero fp fm) (hb z hball).2) (by linear_combination e)
    simpa [Set.mem_insert_iff,Set.mem_singleton_iff] using And.intro f0 f1
  · simp [hf 0 h0]
  · simp [hg u hp,u]
  · rw [neg_mul]
    simp [hg (-u) hm,u]
  · refine ⟨_,?_,(ha 0 h0).2⟩
    apply HasDerivAt.congr_of_eventuallyEq _ (ef h0)
    simpa [Pi.mul_def] using (hasDerivAt_id (0:ℂ)).mul (ha 0 h0).1.hasDerivAt
  · obtain ⟨d,hd,hdn⟩ := deriv_unit_factor
      ((differentiableAt_id.add_const u).mul (hb u hp).1)
      (mul_ne_zero (by simpa [two_mul] using (mul_ne_zero (two_ne_zero: (2:ℂ) ≠ 0) hu)) (hb u hp).2)
    refine ⟨d,?_,hdn⟩
    apply HasDerivAt.congr_of_eventuallyEq _ (eg hp)
    have hh : HasDerivAt (fun w => 1 + (w-u)*((w+u)*b w)) (0+d) u :=
      HasDerivAt.add (hasDerivAt_const u (1:ℂ)) hd
    simpa [Pi.add_def,Pi.mul_def,mul_assoc] using hh
  · rw [neg_mul]
    obtain ⟨d,hd,hdn⟩ := deriv_unit_factor ((differentiableAt_id.sub_const u).mul (hb (-u) hm).1)
      (mul_ne_zero (by intro e; change -u-u=0 at e; apply hu; linear_combination -(1/2:ℂ)*e) (hb (-u) hm).2)
    refine ⟨d,?_,hdn⟩
    apply HasDerivAt.congr_of_eventuallyEq _ (eg hm)
    have hh : HasDerivAt (fun w => 1 + (w- -u)*((w-u)*b w)) (0+d) (-u) :=
      HasDerivAt.add (hasDerivAt_const (-u) (1:ℂ)) hd
    simpa [Pi.add_def,Pi.mul_def,sub_neg_eq_add,mul_assoc,mul_left_comm,mul_comm] using hh

end BelgianChocolate.ControlWitness

namespace BelgianChocolate.ControlWitness

open Complex Metric Set Polynomial
open scoped ComplexConjugate
open BelgianChocolate.SourceDiskPaths BelgianChocolate.HarmonicComparison

private theorem real_poly_conj (p : ℝ[X]) (s : ℂ) : aeval (conj s) p = conj (aeval s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n r => simp [Polynomial.aeval_monomial]

theorem diskController_conj (δ : ℝ) (x y : ℝ[X]) (z : ℂ) :
    diskController δ x y (conj z) = conj (diskController δ x y z) := by
  have e : comparisonQuotient (conj z) = conj (comparisonQuotient z) := by simp [comparisonQuotient]
  simp only [diskController,e,real_poly_conj,map_div₀,map_mul,map_sub,map_pow,map_one]

theorem controller_to_marked {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht' : t < 1)
    (hrel : t^2*(1+δ)=1-δ) {x y : ℝ[X]} (hx : StrictlyStable x)
    (hy : StrictlyStable y) (hq : StrictlyStable (closedLoop δ x y)) :
    MarkedCompetitor t (diskController δ x y) := by
  apply marked_of_disk_factors ht ht' _ (diskUnit 4 y (closedLoop δ x y))
    (diskUnit (-2*(1+(δ:ℂ))) x (closedLoop δ x y))
  · exact fun _ hz => disk_unit_regular (by norm_num) hy hq hz
  · have hn : (1:ℂ)+(δ:ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+δ ≠ 0)
    exact fun _ hz => disk_unit_regular (mul_ne_zero (by norm_num) hn) hx hq hz
  · exact fun _ hz => disk_zero_factor δ x y hq hz
  · exact fun _ hz => disk_one_factor hrel x y hq hz

/-- Forward Cayley implication for every finite real strictly stable controller. -/
theorem feasible_to_marked {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht' : t < 1)
    (hrel : t^2*(1+δ)=1-δ) (hfeas : Feasible δ) :
    ∃ f : ℂ → ℂ, MarkedCompetitor t f ∧ ∀ z, f (conj z) = conj (f z) := by
  obtain ⟨x,y,hx,hy,_,hq⟩ := hfeas
  exact ⟨_,controller_to_marked hδ ht ht' hrel hx hy hq,diskController_conj δ x y⟩

/-- The explicit degree-28 controller yields a real-symmetric marked disk competitor
at the exact parameter `witnessT`, strictly below one tenth. -/
theorem witness_marked : ∃ f : ℂ → ℂ, MarkedCompetitor witnessT f ∧ ∀ z, f (conj z) = conj (f z) := by
  apply feasible_to_marked (δ := (98236947/100000000:ℝ)) (by norm_num)
    witnessT_spec.2.1 (by linarith [witnessT_spec.2.2]) _ witness_feasible
  rw [witnessT_spec.1]; norm_num

end BelgianChocolate.ControlWitness

/-! Comparison of two lifts once the geometric boundary markings are available. -/

namespace BelgianChocolate.HarmonicComparison

open Complex Filter Metric Set Topology BelgianChocolate.ComparisonGraph

private theorem norm_lt_one_of_mem_curvedEdge {w : ℂ} (hw : w ∈ MarkedRealAxis.curvedEdge) : ‖w‖ < 1 := by
  obtain ⟨θ, hθ, rfl⟩ := hw
  have ha : 0 < Real.sqrt (θ * (Real.pi - θ)) := Real.sqrt_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im,
    zero_sub, neg_zero, Real.exp_zero, mul_one]
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)

private theorem continuousAt_comparisonLog_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousAt comparisonLog w :=
  differentiableOn_comparisonLog.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))

/-- Two normalized lifts with the specified curved-edge, real and lower-circle
boundary data agree on the unit disc. The finite set `E` contains the seams
between the arcs. Its points require only the candidate's limit from the
curved-edge arc; a seam outside that arc's closure is covered by the bottom
filter case. -/
theorem eqOn_of_markedLifts {f₀ f₁ : ℂ → ℂ} {G E : Set ℂ}
    (hf₀ : DifferentiableOn ℂ f₀ (ball 0 1)) (hf₁ : DifferentiableOn ℂ f₁ (ball 0 1))
    (hzero₀ : f₀ 0 = 0) (hzero₁ : f₁ 0 = 0) (hmap₀ : ∀ z ∈ ball (0 : ℂ) 1, ‖f₀ z‖ < 1)
    (hmap₁ : ∀ z ∈ ball (0 : ℂ) 1, ‖f₁ z‖ < 1) (hE : E.Finite) (hGraph : ∀ ξ ∈ G, ‖ξ‖ = 1 → ξ ∉ E →
      ContinuousWithinAt f₁ (closedBall 0 1) ξ ∧ ContinuousWithinAt f₀ (closedBall 0 1) ξ ∧
      f₁ ξ ∈ MarkedRealAxis.curvedEdge ∧ f₀ ξ ∈ MarkedRealAxis.curvedEdge)
    (hOther : ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ ∉ G → ξ ∉ E → (∃ p q : ℂ, Tendsto f₁ (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 p) ∧
        Tendsto f₀ (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 q) ∧ ‖p‖ < 1 ∧ p.im = 0 ∧ ‖q‖ < 1 ∧ q.im = 0) ∨
      (∃ p : ℂ, Tendsto f₀ (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 p) ∧ ‖p‖ = 1 ∧ p.im < 0))
    (hSeams : ∀ ξ ∈ E, ‖ξ‖ = 1 → 𝓝[G] ξ = ⊥ ∨ Tendsto f₀ (𝓝[G] ξ) (𝓝[MarkedRealAxis.curvedEdge] (1 : ℂ)) ∨
        Tendsto f₀ (𝓝[G] ξ) (𝓝[MarkedRealAxis.curvedEdge] (-1 : ℂ))) :
    EqOn f₁ f₀ (ball 0 1) := by
  classical
  let graphHeight (x : ℝ) : ℝ :=
    if hx : ∃ w ∈ MarkedRealAxis.curvedEdge, (comparisonLog w).re = x
    then (comparisonLog (Classical.choose hx)).im else 0
  have hHeight {w : ℂ} (hw : w ∈ MarkedRealAxis.curvedEdge) :
      (comparisonLog w).im = graphHeight (comparisonLog w).re := by
    have hex : ∃ p ∈ MarkedRealAxis.curvedEdge, (comparisonLog p).re = (comparisonLog w).re := ⟨w, hw, rfl⟩
    simp only [graphHeight, dite_eq_left hex]
    exact curvedEdge_log_same_real hw (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.symm
  have hW₀ : DifferentiableOn ℂ (fun z ↦ comparisonLog (f₀ z)) (ball 0 1) :=
    differentiableOn_comparisonLog.comp hf₀ (fun z hz ↦ mem_ball_zero_iff.mpr (hmap₀ z hz))
  have hW₁ : DifferentiableOn ℂ (fun z ↦ comparisonLog (f₁ z)) (ball 0 1) :=
    differentiableOn_comparisonLog.comp hf₁ (fun z hz ↦ mem_ball_zero_iff.mpr (hmap₁ z hz))
  have hM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      |(comparisonLog (f₁ z) - comparisonLog (f₀ z)).im| ≤ Real.pi := by
    obtain ⟨hl₀, hu₀⟩ := abs_lt.mp (abs_im_comparisonLog_lt (hmap₀ z hz))
    obtain ⟨hl₁, hu₁⟩ := abs_lt.mp (abs_im_comparisonLog_lt (hmap₁ z hz))
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith
  have heq := eqOn_of_graph_and_boundary_lowerBounds (G := G) (g := graphHeight)
    hW₀ hW₁ (by simp [hzero₀]) (by simp [hzero₁]) hM hE (by
      intro ξ hξG hξ hξE
      obtain ⟨hc₁, hc₀, hr₁, hr₀⟩ := hGraph ξ hξG hξ hξE
      have hk₁ : ContinuousWithinAt (fun z ↦ comparisonLog (f₁ z)) (closedBall 0 1) ξ :=
        ContinuousAt.comp_continuousWithinAt (g := comparisonLog) (f := f₁)
          (continuousAt_comparisonLog_of_norm_lt_one (norm_lt_one_of_mem_curvedEdge hr₁)) hc₁
      have hk₀ : ContinuousWithinAt (fun z ↦ comparisonLog (f₀ z)) (closedBall 0 1) ξ :=
        ContinuousAt.comp_continuousWithinAt (g := comparisonLog) (f := f₀)
          (continuousAt_comparisonLog_of_norm_lt_one (norm_lt_one_of_mem_curvedEdge hr₀)) hc₀
      exact ⟨hk₁, hk₀, hHeight hr₁, hHeight hr₀, curvedEdge_log_im_nonneg hr₁⟩) (by
      intro ξ hξ hξG hξE
      rcases hOther ξ hξ hξG hξE with ⟨p, q, h₁, h₀, hp, hpi, hq, hqi⟩ | ⟨p, h₀, hp, hpi⟩
      · exact im_comparisonLog_difference_lower_at_realValues h₁ h₀ hp hpi hq hqi
      · exact im_comparisonLog_difference_lower_at_lowerCircle h₀ hp hpi hmap₁) (by
      intro ξ hξE hξ
      rcases hSeams ξ hξE hξ with h | h | h
      · rw [h]
        exact tendsto_bot
      · exact tendsto_curvedEdge_log_im_one.comp h
      · exact tendsto_curvedEdge_log_im_neg_one.comp h)
  intro z hz
  exact injOn_comparisonLog (mem_ball_zero_iff.mpr (hmap₁ z hz)) (mem_ball_zero_iff.mpr (hmap₀ z hz)) (heq hz)

end BelgianChocolate.HarmonicComparison

namespace BelgianChocolate.HarmonicComparison
open Complex Filter Metric Set Topology BelgianChocolate.MarkedAxisSlit

/-- Markings required of the candidate on the upper half-disk and its three
open edges. The endpoint condition refers to either end of the curved edge. -/
structure ComparisonCandidate (ts : ℝ) (Φ : ℂ → ℂ) : Prop where
  differentiable : DifferentiableOn ℂ Φ comparisonHalfDisk
  maps : MapsTo Φ comparisonHalfDisk (ball 0 1)
  center : Φ ((ts:ℂ)*Complex.I) = 0
  continuous : ContinuousOn Φ (closure comparisonHalfDisk)
  negative : ∀ x ∈ Ioo (-1:ℝ) 0, Φ (x:ℂ) ∈ MarkedRealAxis.curvedEdge
  positive : ∀ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (-1:ℝ) 0, Φ (x:ℂ)=(y:ℂ)
  outer : MapsTo Φ comparisonOuterArc {p | ‖p‖=1 ∧ p.im<0}
  endValues : ∀ x ∈ ({-1,0}:Set ℂ), Φ x=1 ∨ Φ x= -1

private noncomputable def graphArc (η : ℂ → ℂ) : Set ℂ := sphere 0 1 ∩ η ⁻¹' (Complex.ofReal '' Ioo (-1:ℝ) 0)
private noncomputable def seamSet (η : ℂ → ℂ) : Set ℂ := sphere 0 1 ∩ η ⁻¹' comparisonSeams

private theorem candidate_seam {ts : ℝ} {η Φ : ℂ → ℂ} (hη : CenteredComparisonChart ts η)
    (hΦ : ComparisonCandidate ts Φ) {ξ : ℂ} (he : ξ ∈ seamSet η) :
    𝓝[graphArc η] ξ = ⊥ ∨ Tendsto (fun z ↦ Φ (η z)) (𝓝[graphArc η] ξ) (𝓝[MarkedRealAxis.curvedEdge] (1:ℂ)) ∨
      Tendsto (fun z ↦ Φ (η z)) (𝓝[graphArc η] ξ) (𝓝[MarkedRealAxis.curvedEdge] (-1:ℂ)) := by
  by_cases hb : 𝓝[graphArc η] ξ = ⊥
  · exact Or.inl hb
  let _ : NeBot (𝓝[graphArc η] ξ) := ⟨hb⟩
  have hsub : graphArc η ⊆ closedBall (0:ℂ) 1 := fun _ hz ↦ sphere_subset_closedBall hz.1
  have hξ : ξ ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall he.1
  have hηlim := (hη.closed_continuous ξ hξ).mono hsub
  have hr : (η ξ).re ≤ 0 := by
    apply le_of_tendsto ((Complex.continuous_re.continuousAt).tendsto.comp hηlim)
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨x,hx,hh⟩ := hz.2
    change (η z).re ≤ 0
    rw [← hh]; exact hx.2.le
  have hh : η ξ ∈ ({-1,0}:Set ℂ) := by
    have hs := he.2
    change η ξ ∈ ({-1,0,1}:Set ℂ) at hs; simp only [mem_insert_iff,mem_singleton_iff] at hs ⊢
    rcases hs with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hr; norm_num at hr
  have hlim : Tendsto (fun z ↦ Φ (η z)) (𝓝[graphArc η] ξ) (𝓝[MarkedRealAxis.curvedEdge] (Φ (η ξ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((hΦ.continuous.comp hη.closed_continuous hη.closed_bij.mapsTo) ξ hξ).mono hsub,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨x,hx,hh⟩ := hz.2
    rw [← hh]; exact hΦ.negative x hx
  exact Or.inr (by rcases hΦ.endValues _ hh with h|h; exact Or.inl (h ▸ hlim); exact Or.inr (h ▸ hlim))

private theorem scale_neg_range {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x ∈ Ioo (-1:ℝ) 0) :
    r*x ∈ Ioo (-1:ℝ) 0 :=
  ⟨by nlinarith [hx.1,mul_nonneg (sub_nonneg.mpr hr') (neg_nonneg.mpr hx.2.le)],mul_neg_of_pos_of_neg hr hx.2⟩

private theorem scale_pos_range {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    r*x ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hr hx.1, (mul_le_of_le_one_left hx.1.le hr').trans_lt hx.2⟩

private theorem real_scaled_cont {r x : ℝ} {φ η : ℂ → ℂ} {ξ : ℂ}
    (hd : DifferentiableOn ℂ φ slit) (hη : ContinuousWithinAt η (closedBall 0 1) ξ)
    (hξ : η ξ=(x:ℂ)) (hrx : |r*x|<1) (hn : r*x ≠ 0) :
    ContinuousWithinAt (fun z ↦ φ ((r:ℂ)*η z)) (closedBall 0 1) ξ := by
  have he : (r:ℂ)*η ξ=((r*x:ℝ):ℂ) := by rw [hξ,Complex.ofReal_mul]
  have hz : (r:ℂ)*η ξ ∈ slit := by
    rw [he]; exact ⟨by simpa only [Complex.norm_real,Real.norm_eq_abs] using hrx, Or.inl hn⟩
  exact ContinuousAt.comp_continuousWithinAt (g:=φ) (f:=fun z ↦ (r:ℂ)*η z)
    (hd.differentiableAt (isOpen_slit.mem_nhds hz)).continuousAt (continuousWithinAt_const.mul hη)

/-- Once the candidate and the centered chart supply their boundary data,
the scaled comparison forces the parameter and lifts to coincide. -/
theorem eq_parameter_and_lift_of_marked_competitor {t ts : ℝ} (ht : 0<t) (hts : 0<ts) (hle : t≤ts)
    {η Φ φ : ℂ → ℂ} (hη : CenteredComparisonChart ts η) (hΦ : ComparisonCandidate ts Φ)
    (hd : DifferentiableOn ℂ φ slit) (hm : ∀ z ∈ slit, ‖φ z‖<1) (hz : φ ((t:ℂ)*Complex.I)=0)
    (hn : ∀ x ∈ Ioo (-1:ℝ) 0, φ (x:ℂ) ∈ MarkedRealAxis.curvedEdge)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (-1:ℝ) 0, φ (x:ℂ)=(y:ℂ)) :
    t=ts ∧ EqOn φ Φ comparisonHalfDisk := by
  let r := t/ts
  have hr : 0<r := div_pos ht hts
  have hr' : r≤1 := (div_le_one hts).mpr hle
  have hs : comparisonHalfDisk ⊆ slit := fun _ h ↦ ⟨mem_ball_zero_iff.mp h.1,Or.inr h.2⟩
  have hd' := hd.mono hs
  have hm' : MapsTo φ comparisonHalfDisk (ball 0 1) := fun z h ↦ mem_ball_zero_iff.mpr (hm z (hs h))
  have hfin : (seamSet η).Finite := (comparisonSeams_finite.subset (show η '' seamSet η ⊆ comparisonSeams from
      image_subset_iff.mpr (fun _ h ↦ h.2))).of_finite_image
      (hη.frontier_bij.injOn.mono inter_subset_left)
  apply eq_parameter_and_lifts_of_closedDisc_comparison ht hts hle hη.interior_bij.surjOn hη.outer_surjOn hη.closed_continuous
    (hΦ.continuous.comp hη.closed_continuous hη.closed_bij.mapsTo) hΦ.outer hd'.continuousOn hm'
  apply eqOn_of_markedLifts (G:=graphArc η) (E:=seamSet η)
    (hΦ.differentiable.comp hη.holomorphic hη.interior_bij.mapsTo) (differentiableOn_shrunkLift hr hr' hη.holomorphic hη.interior_bij.mapsTo hd')
    (by change Φ (η 0)=0; rw [hη.zero,hΦ.center]) (shrunkLift_zero hts hη.zero hz)
    (fun _ h ↦ mem_ball_zero_iff.mp (hΦ.maps (hη.interior_bij.mapsTo h))) (shrunkLift_norm_lt_one hr hr' hη.interior_bij.mapsTo hm') hfin
  · intro ξ hG hNorm _
    obtain ⟨x,hx,he⟩ := hG.2
    have hscaled := scale_neg_range hr hr' hx
    have hval : φ ((r:ℂ)*η ξ)=φ ((r*x:ℝ):ℂ) := by rw [← he,Complex.ofReal_mul]
    exact ⟨real_scaled_cont hd (hη.closed_continuous ξ (sphere_subset_closedBall hG.1)) he.symm
      (abs_lt.mpr ⟨hscaled.1,by linarith [hscaled.2]⟩) hscaled.2.ne,
      (hΦ.continuous.comp hη.closed_continuous hη.closed_bij.mapsTo) ξ (sphere_subset_closedBall hG.1),hval ▸ hn _ hscaled,(by change Φ (η ξ) ∈ _; rw [← he]; exact hΦ.negative _ hx)⟩
  · intro ξ hNorm hG hE
    have hξ : ξ ∈ sphere (0:ℂ) 1 := by simpa [mem_sphere,dist_eq_norm] using hNorm
    have hξcl := sphere_subset_closedBall hξ
    have hpart := frontier_comparisonHalfDisk_other (hη.frontier_bij.mapsTo hξ) (fun h ↦ hE ⟨hξ,h⟩)
    rcases hpart with houter|hneg|⟨x,hx,he⟩
    · exact Or.inr ⟨_,((hΦ.continuous.comp hη.closed_continuous hη.closed_bij.mapsTo) ξ hξcl).mono ball_subset_closedBall,(hΦ.outer houter).1,(hΦ.outer houter).2⟩
    · exact (hG ⟨hξ,hneg⟩).elim
    · have hscaled := scale_pos_range hr hr' hx
      obtain ⟨v,hv,hvφ⟩ := hp _ hscaled
      obtain ⟨q,hq,hqΦ⟩ := hΦ.positive _ hx
      have hval : φ ((r:ℂ)*η ξ)=(v:ℂ) := by rw [← he,← Complex.ofReal_mul,hvφ]
      have hval' : Φ (η ξ)=(q:ℂ) := he ▸ hqΦ
      have hl := real_scaled_cont hd (hη.closed_continuous ξ hξcl) he.symm
        (abs_lt.mpr ⟨by linarith [hscaled.1],hscaled.2⟩) hscaled.1.ne'
      refine Or.inl ⟨_,_,hl.mono ball_subset_closedBall,((hΦ.continuous.comp hη.closed_continuous hη.closed_bij.mapsTo) ξ hξcl).mono ball_subset_closedBall,?_,?_,?_,?_⟩
      · change ‖φ ((r:ℂ)*η ξ)‖<1
        rw [hval]; simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_lt.mpr ⟨hv.1,by linarith [hv.2]⟩
      · change (φ ((r:ℂ)*η ξ)).im=0
        rw [hval]; rfl
      · change ‖Φ (η ξ)‖<1
        rw [hval']; simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_lt.mpr ⟨hq.1,by linarith [hq.2]⟩
      · change (Φ (η ξ)).im=0
        rw [hval']; rfl
  · exact fun _ he _ ↦ candidate_seam hη hΦ he

end BelgianChocolate.HarmonicComparison

namespace BelgianChocolate.HarmonicComparison
open Complex Filter Metric Set Topology BelgianChocolate.SourceDiskPaths BelgianChocolate.ModularLambdaRatio

/-- For an actual, positively normalized competitor, boundary comparison gives
the threshold equality and equality to the candidate everywhere in the unit disk. -/
theorem parameter_and_disk_rigidity_of_candidate {t ts : ℝ}
    (ht : 0<t) (hts : 0<ts) (hts₁ : ts<1) (htSmall : t≤1/10) (hle : t≤ts)
    {Φ f fs : ℂ → ℂ} (hΦ : ComparisonCandidate ts Φ)
    (hfs : MarkedCompetitor ts fs) (hrep : ∀ z ∈ comparisonHalfDisk, cuspU (Φ z)=fs z)
    (hf : MarkedCompetitor t f) (hreal : RealSymmetricOnDisk f)
    {d : ℝ} (hd : HasDerivAt f (d:ℂ) 0) (hpos : 0<d) :
    t=ts ∧ EqOn f fs (ball 0 1) := by
  obtain ⟨η,hη⟩ := exists_centered_comparisonChart hts hts₁
  obtain ⟨φ,hφ,hmap,hfφ,hzero,_,hn,hp⟩ := exists_marked_competitor_lift ht htSmall hf hreal hd hpos
  obtain ⟨he,heq⟩ := eq_parameter_and_lift_of_marked_competitor ht hts hle hη hΦ hφ hmap hzero hn hp
  refine ⟨he,disk_eqOn_of_upper_halfDisk hf hfs ?_⟩
  intro z hz
  have hz' : z ∈ comparisonHalfDisk := comparisonHalfDisk_eq_norm ▸ hz
  have hzslit : z ∈ MarkedAxisSlit.slit := MarkedAxisSlit.upper_subset_slit hz
  rw [← hfφ z hzslit,heq hz',hrep z hz']

/-- Without imposing the sign of the derivative, the only equality cases
are the candidate and its source reflection. -/
theorem parameter_and_disk_rigidity_up_to_reflection {t ts : ℝ}
    (ht : 0<t) (hts : 0<ts) (hts₁ : ts<1) (htSmall : t≤1/10) (hle : t≤ts)
    {Φ f fs : ℂ → ℂ} (hΦ : ComparisonCandidate ts Φ)
    (hfs : MarkedCompetitor ts fs) (hrep : ∀ z ∈ comparisonHalfDisk, cuspU (Φ z)=fs z)
    (hf : MarkedCompetitor t f) (hreal : RealSymmetricOnDisk f) :
    t=ts ∧ (EqOn f fs (ball 0 1) ∨ EqOn f (fun z ↦ fs (-z)) (ball 0 1)) := by
  obtain ⟨g,d,hg,hgm,hgr,hgd,him,hpos⟩ := exists_positive_source_derivative hf hreal
  have hd : (d.re:ℂ)=d := Complex.ext rfl (by simpa using him.symm)
  obtain ⟨he,heq⟩ := parameter_and_disk_rigidity_of_candidate ht hts hts₁ htSmall hle hΦ hfs hrep hgm hgr
    (hd.symm ▸ hgd) hpos
  refine ⟨he,?_⟩
  rcases hg with rfl|rfl
  · exact Or.inl heq
  · right
    intro z hz
    simpa only [neg_neg] using heq (x:=-z) (by simpa using hz)

/-- Given a candidate satisfying the chart and boundary conditions, the
disk feasibility set on (0,1) has its lower endpoint at the candidate. -/
theorem disk_feasible_iff_candidate_le {t ts : ℝ} (ht : 0<t) (hts : 0<ts) (hsmall : ts≤1/10)
    {Φ fs : ℂ → ℂ} (hΦ : ComparisonCandidate ts Φ)
    (hfs : MarkedCompetitor ts fs) (hreal : RealSymmetricOnDisk fs)
    (hrep : ∀ z ∈ comparisonHalfDisk, cuspU (Φ z)=fs z) :
    (∃ f : ℂ → ℂ, MarkedCompetitor t f ∧ RealSymmetricOnDisk f) ↔ ts ≤ t := by
  constructor
  · rintro ⟨f,hf,hr⟩
    by_contra! htlt
    exact htlt.ne (parameter_and_disk_rigidity_up_to_reflection ht hts (by linarith) (htlt.le.trans hsmall) htlt.le hΦ hfs hrep hf hr).1
  · intro hle
    exact disk_feasible_of_le hts hle hfs hreal

/-- The physical feasible parameters in (0,1) form the half-open interval
with the candidate endpoint, conditional on the candidate's construction. -/
theorem disk_feasible_set_of_candidate {ts : ℝ} (hts : 0<ts) (hsmall : ts≤1/10)
    {Φ fs : ℂ → ℂ} (hΦ : ComparisonCandidate ts Φ)
    (hfs : MarkedCompetitor ts fs) (hreal : RealSymmetricOnDisk fs)
    (hrep : ∀ z ∈ comparisonHalfDisk, cuspU (Φ z)=fs z) :
    {t : ℝ | 0<t ∧ t<1 ∧ ∃ f : ℂ → ℂ, MarkedCompetitor t f ∧ RealSymmetricOnDisk f} = Ico ts 1 := by
  ext t
  constructor
  · rintro ⟨ht,ht₁,hf⟩
    exact ⟨(disk_feasible_iff_candidate_le ht hts hsmall hΦ hfs hreal hrep).mp hf,ht₁⟩
  · rintro ⟨hle,ht₁⟩
    exact ⟨hts.trans_le hle,ht₁,disk_feasible_of_le hts hle hfs hreal⟩

/-- Any certified disk witness at or below one tenth puts the constructed
candidate itself into the range covered by the two annulus estimates. -/
theorem candidate_le_of_small_feasible_witness {ts u : ℝ} (hts : 0<ts) (hts₁ : ts<1)
    (hu : 0<u) (huSmall : u≤1/10) {Φ fs g : ℂ → ℂ} (hΦ : ComparisonCandidate ts Φ)
    (hfs : MarkedCompetitor ts fs) (hrep : ∀ z ∈ comparisonHalfDisk, cuspU (Φ z)=fs z)
    (hg : MarkedCompetitor u g) (hreal : RealSymmetricOnDisk g) : ts≤u := by
  by_contra! hlt
  exact hlt.ne (parameter_and_disk_rigidity_up_to_reflection hu hts hts₁ huSmall hlt.le hΦ hfs hrep hg hreal).1

/-- The certified controller witness supplies the small-parameter bound.
Only the actual candidate's realization and boundary data remain as inputs. -/
theorem disk_threshold_of_certified_witness {ts : ℝ} (hts : 0<ts) (hts₁ : ts<1)
    {Φ fs : ℂ → ℂ} (hΦ : ComparisonCandidate ts Φ)
    (hfs : MarkedCompetitor ts fs) (hreal : RealSymmetricOnDisk fs)
    (hrep : ∀ z ∈ comparisonHalfDisk, cuspU (Φ z)=fs z) :
    ts ≤ ControlWitness.witnessT ∧ ts < 1/10 ∧
    {t : ℝ | 0<t ∧ t<1 ∧ ∃ f : ℂ → ℂ, MarkedCompetitor t f ∧ RealSymmetricOnDisk f} = Ico ts 1 ∧
    (∀ f : ℂ → ℂ, MarkedCompetitor ts f → RealSymmetricOnDisk f →
      (∀ d : ℝ, HasDerivAt f (d:ℂ) 0 → 0<d → EqOn f fs (ball 0 1)) ∧
      (EqOn f fs (ball 0 1) ∨ EqOn f (fun z ↦ fs (-z)) (ball 0 1))) := by
  obtain ⟨g,hg,hgr⟩ := ControlWitness.witness_marked
  have h := candidate_le_of_small_feasible_witness hts hts₁
    ControlWitness.witnessT_spec.2.1 ControlWitness.witnessT_spec.2.2.le hΦ hfs hrep hg
    (fun z _ ↦ hgr z)
  have hlt := h.trans_lt ControlWitness.witnessT_spec.2.2
  refine ⟨h,hlt,disk_feasible_set_of_candidate hts hlt.le hΦ hfs hreal hrep,?_⟩
  intro f hf hr
  exact ⟨fun d hd hp ↦ (parameter_and_disk_rigidity_of_candidate
    hts hts hts₁ hlt.le le_rfl hΦ hfs hrep hf hr hd hp).2,
    (parameter_and_disk_rigidity_up_to_reflection hts hts hts₁ hlt.le le_rfl
      hΦ hfs hrep hf hr).2⟩

end BelgianChocolate.HarmonicComparison
