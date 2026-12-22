import Goldberg.Covering.CandidateFillOrder

/-! Extend the descended lambda ratio to a holomorphic function on the
entire disk, with the full zero and one divisors. -/
noncomputable section
open Set Topology Filter
open scoped ENat Classical
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg.CandidateFill

variable {μ : ℝ} {h u v H : ℂ → ℂ}

private theorem extend_analytic (hu : AnalyticAt ℂ u 0)
    (hne : ∀ᶠ w in 𝓝[≠] (0:ℂ), u w ≠ u 0)
    (hp : ∀ᶠ z in 𝓝[≠] (u 0), z ∈ punctures μ)
    (hH : AnalyticOnNhd ℂ H (punctures μ))
    (hc : ContinuousAt (H ∘ u) 0) : AnalyticAt ℂ H (u 0) := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · exact hp.mono fun z hz => (hH z hz).differentiableAt
  · exact continuousAt_iff_punctured_nhds.mpr
      (transfer_limit hu hne (continuousAt_iff_punctured_nhds.mp hc))

private theorem punctured_pair {a b : ℂ} (ha : a ∈ disk) (hab : a ≠ b) :
    ∀ᶠ z in 𝓝[≠] a, z ∈ disk \ {a,b} := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [disk_open.mem_nhds ha, isOpen_ne.mem_nhds hab] with z hz hn h
  exact ⟨hz,fun he => (mem_insert_iff.mp he).elim h hn⟩

private theorem divisors {a b : ℂ} (ha : a ∈ disk) (hb : b ∈ disk)
    (hH : DifferentiableOn ℂ H disk) (ha0 : H a = 0) (hb1 : H b = 1)
    (hua : analyticOrderAt H a = 2) (hvb : analyticOrderAt (swap H) b = 1)
    (ho : ∀ z ∈ disk \ {a,b}, H z ≠ 0 ∧ H z ≠ 1) : Triple H a a b := by
  refine ⟨hH,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa using ha
  · intro z hz
    by_cases he : z = a
    · subst z
      norm_num [Multiset.count_cons,Multiset.count_singleton,hua]
    have hn : H z ≠ 0 := by
      by_cases e : z = b
      · rw [e,hb1]
        exact one_ne_zero
      · exact (ho z ⟨hz,by simp [he,e]⟩).1
    rw [analyticOrderAt_eq_zero.mpr (.inr hn)]
    simp [he]
  · simpa using hb
  · intro z hz
    by_cases he : z = b
    · subst z
      simp [hvb]
    have hn : H z ≠ 1 := by
      by_cases e : z = a
      · rw [e,ha0]
        exact zero_ne_one
      · exact (ho z ⟨hz,by simp [he,e]⟩).2
    rw [analyticOrderAt_eq_zero.mpr (.inr (show swap H z ≠ 0 from sub_ne_zero.mpr hn.symm))]
    simp [he]

/-- Neither an unramified parameter at the cusp nor a priori regularity
of the descended function at a puncture is required. -/
theorem Charts.fill (hc : Charts μ h u v)
    (hd : AnalyticOnNhd ℂ h (punctures μ))
    (ho : ∀ z ∈ punctures μ, h z ≠ 0 ∧ h z ≠ 1)
    (eu : u 0 = -(μ : ℂ)) (ev : v 0 = (μ : ℂ)) :
    ∃ H, Triple H (-(μ : ℂ)) (-(μ : ℂ)) (μ : ℂ) ∧ EqOn H h (punctures μ) := by
  have huv := (hc.endpoints hd ho).2.2
  have hp : punctures μ = disk \ {u 0, v 0} := by rw [eu,ev]; rfl
  let H (z : ℂ) := if z = u 0 then 0 else if z = v 0 then 1 else h z
  have h0 : H (u 0) = 0 := by simp [H]
  have h1 : H (v 0) = 1 := by simp [H,huv.symm]
  have heq : EqOn H h (punctures μ) := by
    rw [hp]
    intro z hz
    have hn := hz.2
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
    simp [H,hn]
  have hopen : IsOpen (punctures μ) :=
    disk_open.sdiff ((finite_singleton (μ:ℂ)).insert (-(μ:ℂ))).isClosed
  have hH : AnalyticOnNhd ℂ H (punctures μ) := fun z hz =>
    (hd z hz).congr (heq.symm.eventuallyEq_of_mem (hopen.mem_nhds hz))
  have hleft : H ∘ u =ᶠ[𝓝 0] cuspLambda ∘ (fun w : ℂ => w^2) := by
    filter_upwards [disk_open.mem_nhds disk_zero] with w hw
    by_cases e : w = 0
    · simp [e,h0,cuspLambda_zero]
    exact (heq (hc.left w hw e).1).trans (hc.left w hw e).2.1
  have hright : H ∘ v =ᶠ[𝓝 0] (fun w => 1 - cuspLambda w) := by
    filter_upwards [disk_open.mem_nhds disk_zero] with w hw
    by_cases e : w = 0
    · simp [e,h1,cuspLambda_zero]
    exact (heq (hc.right w hw e).1).trans (hc.right w hw e).2
  have hAu : AnalyticAt ℂ H (u 0) := by
    refine extend_analytic hc.au ?_ ?_ hH ?_
    · filter_upwards [near_zero] with w hw e
      have hn := (hc.left w hw.1 hw.2).1
      rw [hp,e] at hn
      exact hn.2 (mem_insert _ _)
    · rw [hp]
      exact punctured_pair hc.iu huv
    · have ht : ContinuousAt cuspLambda ((fun w : ℂ => w^2) 0) := by simpa using cusp_analytic.continuousAt
      exact (ht.comp (f := fun w : ℂ => w^2) (x := (0:ℂ)) (show ContinuousAt (fun w : ℂ => w^2) 0 by fun_prop)).congr hleft.symm
  have hAv : AnalyticAt ℂ H (v 0) := by
    refine extend_analytic hc.av ?_ ?_ hH ?_
    · filter_upwards [near_zero] with w hw e
      have hn := (hc.right w hw.1 hw.2).1
      rw [hp,e] at hn
      exact hn.2 (by simp)
    · rw [hp,pair_comm]
      exact punctured_pair hc.iv huv.symm
    · exact (continuousAt_const.sub cusp_analytic.continuousAt).congr hright.symm
  have hHd : DifferentiableOn ℂ H disk := by
    intro z hz
    by_cases e : z ∈ ({u 0,v 0} : Set ℂ)
    · rcases mem_insert_iff.mp e with rfl | e
      · exact hAu.differentiableAt.differentiableWithinAt
      · rw [mem_singleton_iff] at e
        rw [e]
        exact hAv.differentiableAt.differentiableWithinAt
    · have hzp : z ∈ punctures μ := hp.symm ▸ (show z ∈ disk \ {u 0,v 0} from ⟨hz,e⟩)
      exact (hH z hzp).differentiableAt.differentiableWithinAt
  refine ⟨H,?_,heq⟩
  have hdv : AnalyticAt ℂ (swap H) (v 0) :=
    (swap_holo hHd).analyticAt (disk_open.mem_nhds hc.iv)
  suffices Triple H (u 0) (u 0) (v 0) by rwa [eu,ev] at this
  apply divisors hc.iu hc.iv hHd h0 h1
  · exact order_left hAu hc.au hleft (near_zero.mono fun w hw => (hc.left w hw.1 hw.2).2.2)
  · apply order_right hdv hc.av
    filter_upwards [hright] with w hw
    change 1 - (H ∘ v) w = _
    rw [hw,sub_sub_cancel]
  · rw [← hp]
    intro z hz
    rw [heq hz]
    exact ho _ hz

end Goldberg.CandidateFill
