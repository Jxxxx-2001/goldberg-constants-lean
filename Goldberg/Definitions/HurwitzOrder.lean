import Goldberg.Definitions.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Compare divisors by a locally uniform bound on quotients. -/
namespace Goldberg.Hurwitz
open Filter Set Metric Complex
open scoped Topology ENat
noncomputable section

variable {f g : ℂ → ℂ} {z : ℂ}

/-- If a germ is bounded by a constant times another analytic germ, then it
vanishes to at least as high an order. -/
theorem order_of_bound (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    {C : ℝ} (h : ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ C * ‖g w‖) :
    analyticOrderAt g z ≤ analyticOrderAt f z := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  obtain ⟨u,hu,hun,heu⟩ := hf.analyticOrderAt_eq_natCast.mp hn.symm
  have hng : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g z := by
    by_cases e : analyticOrderAt g z = ⊤
    · exact e.symm ▸ le_top
    obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp e
    rw [← hn, ← hm] at hlt
    rw [← hm]
    exact_mod_cast Nat.succ_le_of_lt (show n < m by exact_mod_cast hlt)
  obtain ⟨v,hv,hev⟩ := (natCast_le_analyticOrderAt hg).mp hng
  have hlocal : ∀ᶠ w in 𝓝[≠] z, ‖u w‖ ≤ C * (‖w-z‖ * ‖v w‖) := by
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
      heu.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds] with w hw hb h1 h2
    have hp : 0 < ‖w-z‖^n := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) n
    simp only [h1,h2,smul_eq_mul,norm_mul,norm_pow,pow_succ] at hb
    apply le_of_mul_le_mul_left _ hp
    convert hb using 1
    ring
  have hcont : ContinuousAt (fun w => C * (‖w-z‖ * ‖v w‖)) z :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.mul hv.continuousAt.norm)
  have he := le_of_tendsto_of_tendsto
    (hu.continuousAt.norm.continuousWithinAt (s := {z}ᶜ))
    (hcont.continuousWithinAt (s := {z}ᶜ)) hlocal
  exact hun (by simpa using he)

/-- A nontrivial analytic function admits a small zero-free circle about any point. -/
theorem avoiding_circle (hg : DifferentiableOn ℂ g disk)
    {x : ℂ} (hx : x ∈ disk) (hne : g x ≠ 0) (hz : z ∈ disk) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ disk ∧ ∀ w ∈ sphere z r, g w ≠ 0 := by
  have ha := hg.analyticOnNhd disk_open
  have he : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := by
    refine (ha z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    exact hne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected hz h hx)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (disk_open.mem_nhds hz) (eventually_nhdsWithin_iff.mp he))
  refine ⟨r,hr,fun w hw => (hr' hw).1,?_⟩
  intro w hw
  have hdist : dist w z = r := mem_sphere.mp hw
  exact (hr' (sphere_subset_closedBall hw)).2 (show w ≠ z from dist_pos.mp (hdist.trans_gt hr))

variable {ι : Type*} {l : Filter ι} {F G : ι → ℂ → ℂ}

/-- Allow the evaluation point and the function index to vary simultaneously. -/
def Joint (F : ι → ℂ → ℂ) (f : ℂ → ℂ) (l : Filter ι) : Prop :=
  ∀ z ∈ disk, Tendsto (fun p : ι × ℂ => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f z))

theorem joint_of_local (hf : ContinuousOn f disk)
    (h : TendstoLocallyUniformlyOn F f l disk) : Joint F f l := by
  intro z hz
  have he := (disk_open.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h) z hz
  exact ((hf.continuousAt (disk_open.mem_nhds hz)).tendsto.comp tendsto_snd).congr_uniformity he

theorem Joint.eval (h : Joint F f l) {A : ι → ℂ}
    (hA : Tendsto A l (𝓝 z)) (hz : z ∈ disk) :
    Tendsto (fun i => F i (A i)) l (𝓝 (f z)) :=
  (h z hz).comp (tendsto_id.prodMk hA)

theorem Joint.at_pt (h : Joint F f l) (hz : z ∈ disk) :
    Tendsto (fun i => F i z) l (𝓝 (f z)) :=
  h.eval tendsto_const_nhds hz

/-- On a compact subset avoiding the limiting denominator, the quotients
are eventually uniformly bounded. -/
theorem ratio_bound {K : Set ℂ} (hk : IsCompact K) (hsub : K ⊆ disk)
    (hf : ContinuousOn f disk) (hg : ContinuousOn g disk)
    (hF : Joint F f l) (hG : Joint G g l) (hne : ∀ w ∈ K, g w ≠ 0) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ w ∈ K, G i w ≠ 0 ∧ ‖F i w / G i w‖ ≤ C := by
  have hc : ContinuousOn (fun w => f w / g w) K := (hf.mono hsub).div (hg.mono hsub) hne
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  let S : Set (ι × ℂ) := {p | G p.1 p.2 ≠ 0 ∧ ‖F p.1 p.2 / G p.1 p.2‖ ≤ C+1}
  have hs : S ∈ l ×ˢ 𝓝ˢ K := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro w hw
    have ht := ((hF w (hsub hw)).div (hG w (hsub hw)) (hne w hw)).norm
    have hb : ‖f w / g w‖ < C + 1 :=
      (hC w hw).trans_lt (lt_add_one C)
    exact ((hG w (hsub hw)).eventually_ne (hne w hw)).and
      (ht.eventually (ge_mem_nhds hb))
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hs
  refine ⟨C+1,?_⟩
  filter_upwards [hs] with i hi
  exact fun w hw => hst (show (i,w) ∈ s ×ˢ t from ⟨hi,subset_of_mem_nhdsSet ht hw⟩)

/-- If Gᵢ analytically divides Fᵢ, the same order inequality holds in the
limit provided the limiting divisor is not the zero function. No uniform
bound on the quotient across the whole disk is required. -/
theorem order_of_divides [l.NeBot]
    (hf : DifferentiableOn ℂ f disk) (hg : DifferentiableOn ℂ g disk)
    (hF : Joint F f l) (hG : Joint G g l)
    (hdiv : ∀ i, ∃ u : ℂ → ℂ, DifferentiableOn ℂ u disk ∧
      ∀ w ∈ disk, F i w = u w * G i w)
    {x : ℂ} (hx : x ∈ disk) (hne : g x ≠ 0) (hz : z ∈ disk) :
    analyticOrderAt g z ≤ analyticOrderAt f z := by
  obtain ⟨r,hr,hsub,hgn⟩ := avoiding_circle hg hx hne hz
  obtain ⟨C,hC⟩ := ratio_bound (isCompact_sphere z r) (sphere_subset_closedBall.trans hsub)
    hf.continuousOn hg.continuousOn hF hG hgn
  apply order_of_bound (hf.analyticOnNhd disk_open z hz) (hg.analyticOnNhd disk_open z hz) (C := C)
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hd : w ∈ disk := hsub (ball_subset_closedBall hw)
  refine le_of_tendsto_of_tendsto (hF.at_pt hd).norm
    (tendsto_const_nhds.mul (hG.at_pt hd).norm) ?_
  filter_upwards [hC] with i hi
  obtain ⟨u,hu,he⟩ := hdiv i
  have hu' : ∀ v ∈ frontier (ball z r), ‖u v‖ ≤ C := by
    rw [frontier_ball _ hr.ne']
    intro v hv
    obtain ⟨hne',hb⟩ := hi v hv
    rwa [he v (hsub (sphere_subset_closedBall hv)), mul_div_cancel_right₀ _ hne'] at hb
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball)
    (hu.diffContOnCl_ball hsub) hu' (subset_closure hw)
  change ‖F i w‖ ≤ C * ‖G i w‖
  rw [he w hd,norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end
end Goldberg.Hurwitz
