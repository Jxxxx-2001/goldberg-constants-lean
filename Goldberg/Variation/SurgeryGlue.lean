import Goldberg.Variation.SurgeryRange
import Goldberg.Variation.SurgeryMotion
import Goldberg.Variation.SurgeryInner

/-! A positive-width overlap is enough for gluing. In particular, no boundary
extension of the competitor on the unit circle is involved. -/
open Filter Metric Set
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace Goldberg.Surgery

theorem glue_overlap {c : ℂ} {ρ r : ℝ} (hρ : ρ < r)
    {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (collar c ρ))
    (hv : DifferentiableOn ℂ v (ball c r))
    (he : EqOn u v (collar c ρ ∩ ball c r)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧
      (∀ z ∈ collar c ρ, g =ᶠ[𝓝 z] u) ∧ EqOn g v (closedBall c ρ) := by
  let g : ℂ → ℂ := (collar c ρ).piecewise u v
  have ho {z : ℂ} (hz : z ∈ collar c ρ) : g =ᶠ[𝓝 z] u := by
    filter_upwards [(collar_open c ρ).mem_nhds hz] with w hw
    exact piecewise_eq_of_mem _ _ _ hw
  have hi : EqOn g v (ball c r) := by
    intro z hz
    by_cases h : z ∈ collar c ρ
    · exact (ho h).self_of_nhds.trans (he ⟨h,hz⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨g, ?_, fun _ hz => ho hz, hi.mono (closedBall_subset_ball hρ)⟩
  intro z hz
  by_cases h : z ∈ collar c ρ
  · exact ((hu.differentiableAt ((collar_open c ρ).mem_nhds h)).congr_of_eventuallyEq
      (ho h)).differentiableWithinAt
  have hz' : z ∈ closedBall c ρ := by
    by_contra h'
    exact h ⟨hz,h'⟩
  have hb := isOpen_ball.mem_nhds (closedBall_subset_ball hρ hz')
  exact ((hv.differentiableAt hb).congr_of_eventuallyEq
    (hi.eventuallyEq_of_mem hb)).differentiableWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Assemble the marked-fibre deformation from a solution of the analytic
matching problem on an open overlap. The matching condition is solely
a function identity, and does not involve any root counts. -/
theorem deformation_of_overlap {ρ r R : ℝ} {c : ℂ} {f g : ℂ → ℂ}
    (hp : 0 < ρ) (hρ : ρ < r) (hr : r < R) (hR : ‖c‖ + R < 1)
    (hf : DifferentiableOn ℂ f disk) (hg : ContinuousOn g (closedBall c R))
    (hb : ∀ z ∈ closedBall c R, f z ∉ ({0,1} : Set ℂ))
    (d : ℂ × ℂ) (a : E → ℕ → ℂ) (ha : ∀ x, Summable (fun n => ‖a x n‖))
    (hn : ∀ x, (∑' n, ‖a x n‖) ≤ ‖x‖)
    {O I : ℂ → E →L[ℝ] ℂ}
    (hO : ∀ z : ℂ, ‖z‖ ≤ 1 → ρ ≤ ‖z-c‖ → ∀ x, O z x = outerSeries c ρ (a x) z)
    (hI : ∀ z ∈ closedBall c ρ, ∀ x : E, ‖I z x‖ ≤ 2 * ‖x‖)
    {q : E} {v : ℝ → E} (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0)
    (hq : a q = poleMode d.2 ρ)
    (han : ∀ p ∈ marked f, AnalyticAt ℝ (exterior d.1 q O v) (0,p))
    (hcont : ∀ᶠ t in 𝓝 (0 : ℝ),
      DiffContOnCl ℂ (fun z => exterior d.1 q O v (t,z)) (collar c ρ))
    (hmatch : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let F := fun z => f (innerTrace d.1 q I v t z) + t • g (innerTrace d.1 q I v t z)
      DifferentiableOn ℂ F (ball c r) ∧
      EqOn (f ∘ fun z => exterior d.1 q O v (t,z)) F (collar c ρ ∩ ball c r)) :
    Deformation f c d (collar c ρ) (exterior d.1 q O v) := by
  have hsmall : ‖c‖ + ρ < 1 := by linarith
  have hcollar (p : ℂ) (hm : p ∈ marked f) : p ∈ collar c ρ := by
    refine ⟨hm.1, ?_⟩
    intro he
    apply hb p (closedBall_subset_closedBall (hρ.trans hr).le he)
    simpa only [mem_insert_iff, mem_singleton_iff] using hm.2
  refine ⟨sdiff_subset, fun p hm => (collar_open c ρ).mem_nhds (hcollar p hm),
    fun p _ => by simp [exterior,hv], han, ?_, ?_, ?_, ?_⟩
  · intro p hm
    obtain ⟨h1,h2⟩ := closure_collar (subset_closure (hcollar p hm))
    have hpc : p ≠ c := by
      intro he
      simp [he] at h2
      linarith
    apply exterior_jac d.1 d.2 c hv hd O p _ (han p hm)
    rw [hO p h1 h2, hq]
    exact outerSeries_pole hp (by linarith) h1 hpc d.2
  · refine exterior_uniform (D := collar c ρ) (fun z hz => (mem_disk.mp hz.1).le) d.1 hv hd ?_
    intro z hz x
    obtain ⟨h1,h2⟩ := closure_collar (subset_closure hz)
    rw [hO z h1 h2]
    exact (outerSeries_bound hp hsmall h1 h2 (ha x)).trans
      (mul_le_mul_of_nonneg_left (hn x) (by norm_num))
  · filter_upwards [hcont] with t ht
    exact fun _ hz => ht.differentiableOn.analyticAt ((collar_open c ρ).mem_nhds hz)
  · have hsub : closedBall c R ⊆ disk := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm] at hz
      exact mem_disk.mpr (by linarith [norm_le_norm_sub_add z c])
    have havoid := inner_avoids hp (hρ.trans hr) hR d.1 hv hd hI
      ((finite_singleton (1:ℂ)).insert 0) (hf.continuousOn.mono hsub) hg hb
    have hmaps := exterior_maps hp hsmall a ha hn hO d.1 hv hd hcont
    have hpos : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
      nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
    filter_upwards [hmaps.filter_mono hpos, hcont.filter_mono nhdsWithin_le_nhds,
      havoid.filter_mono nhdsWithin_le_nhds, hmatch] with t hm hc hav hma
    have hm' := hm.mono_left subset_closure
    obtain ⟨G,hG,ho,hi⟩ := glue_overlap hρ (hf.comp hc.differentiableOn hm') hma.1 hma.2
    refine ⟨fun _ hz => hm' hz, G,hG,ho,?_⟩
    intro z hz hne
    have hzc : z ∈ closedBall c ρ := by
      by_contra hh
      exact hne ⟨hz,hh⟩
    rw [hi hzc]
    exact ⟨fun e => hav z hzc (Or.inl e), fun e => hav z hzc (Or.inr e)⟩

end Goldberg.Surgery
