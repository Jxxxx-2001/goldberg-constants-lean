import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Inverse

open Complex Set Metric Filter Function
open scoped Topology

namespace Goldberg.TwoPoint

/-- Fill a puncture while retaining values in the open unit disk. -/
theorem fill_puncture {U : Set ℂ} {c : ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hc : c ∈ U)
    (hd : DifferentiableOn ℂ g (U \ {c}))
    (hm : MapsTo g (U \ {c}) (ball 0 1)) :
    ∃ G : ℂ → ℂ, EqOn G g (U \ {c}) ∧ DifferentiableOn ℂ G U ∧ MapsTo G U (ball 0 1) := by
  classical
  let G := update g c (limUnder (𝓝[≠] c) g)
  have he : EqOn G g (U \ {c}) := fun _ hz => update_of_ne hz.2 _ _
  have hdG : DifferentiableOn ℂ G U :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (hU.mem_nhds hc) hd
      ⟨1, fun _ ⟨z, hz, h⟩ => h ▸ (mem_ball_zero_iff.mp (hm hz)).le⟩
  refine ⟨G, he, hdG, ?_⟩
  have hpunc : ∀ᶠ z in 𝓝[≠] c, z ∈ U \ {c} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hc)) self_mem_nhdsWithin
  have hlt : ∀ᶠ z in 𝓝[≠] c, ‖G z‖ < 1 := hpunc.mono fun z hz => by
    rw [he hz]
    exact mem_ball_zero_iff.mp (hm hz)
  have hle : ‖G c‖ ≤ 1 := le_of_tendsto
    ((hdG.differentiableAt (hU.mem_nhds hc)).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (hlt.mono fun _ h => h.le)
  have hmaps {z : ℂ} (hz : z ∈ U) (hne : z ≠ c) : ‖G z‖ < 1 := by
    rw [he ⟨hz,hne⟩]
    exact mem_ball_zero_iff.mp (hm ⟨hz,hne⟩)
  intro z hz
  rw [mem_ball_zero_iff]
  by_cases hne : z = c
  · subst z
    apply lt_of_le_of_ne hle
    intro heq
    have hmax : IsLocalMax (norm ∘ G) c := by
      filter_upwards [hU.mem_nhds hc] with w hw
      change ‖G w‖ ≤ ‖G c‖
      by_cases hwc : w = c
      · rw [hwc]
      · rw [heq]
        exact (hmaps hw hwc).le
    have hdiff : ∀ᶠ w in 𝓝 c, DifferentiableAt ℂ G w := by
      filter_upwards [hU.mem_nhds hc] with w hw
      exact hdG.differentiableAt (hU.mem_nhds hw)
    have hconst := (Complex.norm_eventually_eq_of_isLocalMax hdiff hmax).filter_mono
      (nhdsWithin_le_nhds (s := ({c} : Set ℂ)ᶜ))
    obtain ⟨w, hw, hw'⟩ := (hlt.and hconst).exists
    exact hw.ne (hw'.trans heq)
  · exact hmaps hz hne

/-- Fill one puncture while preserving a continuous factorization. -/
private theorem fill_factor {U : Set ℂ} {c : ℂ} {g h f : ℂ → ℂ}
    (hU : IsOpen U) (hc : c ∈ U) (hd : DifferentiableOn ℂ g (U \ {c}))
    (hm : MapsTo g (U \ {c}) (ball 0 1)) (hh : ContinuousOn h (ball 0 1))
    (hf : ContinuousOn f U) (he : EqOn (h ∘ g) f (U \ {c})) :
    ∃ G : ℂ → ℂ, EqOn G g (U \ {c}) ∧ DifferentiableOn ℂ G U ∧
      MapsTo G U (ball 0 1) ∧ EqOn (h ∘ G) f U := by
  obtain ⟨G, heG, hdG, hmG⟩ := fill_puncture hU hc hd hm
  refine ⟨G, heG, hdG, hmG, fun z hz => ?_⟩
  have he' : EqOn (h ∘ G) f (U \ {c}) := fun w hw => by
    change h (G w) = f w
    rw [heG hw]
    exact he hw
  by_cases hne : z = c
  · subst z
    have hpunc : ∀ᶠ w in 𝓝[≠] c, w ∈ U \ {c} :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hc)) self_mem_nhdsWithin
    have hlim := ((hh.comp hdG.continuousOn hmG).continuousAt (hU.mem_nhds hc)).tendsto
    have hlim' := (hf.continuousAt (hU.mem_nhds hc)).tendsto
    exact tendsto_nhds_unique_of_eventuallyEq (hlim.mono_left nhdsWithin_le_nhds)
      (hlim'.mono_left nhdsWithin_le_nhds) (hpunc.mono fun _ hw => he' hw)
  · exact he' ⟨hz,hne⟩

/-- Extend a disk-valued lift across its two missing points. -/
theorem extend_two_punctures {a s : ℂ} {g h f : ℂ → ℂ}
    (ha : a ∈ ball 0 1) (hs : s ∈ ball 0 1) (has : a ≠ s)
    (hd : DifferentiableOn ℂ g (ball 0 1 \ {a,s}))
    (hm : MapsTo g (ball 0 1 \ {a,s}) (ball 0 1))
    (hh : ContinuousOn h (ball 0 1)) (hf : ContinuousOn f (ball 0 1))
    (he : EqOn (h ∘ g) f (ball 0 1 \ {a,s})) :
    ∃ ψ : ℂ → ℂ, EqOn ψ g (ball 0 1 \ {a,s}) ∧ DifferentiableOn ℂ ψ (ball 0 1) ∧
      MapsTo ψ (ball 0 1) (ball 0 1) ∧ EqOn (h ∘ ψ) f (ball 0 1) := by
  have heq : (ball (0:ℂ) 1 \ {s}) \ {a} = ball 0 1 \ {a,s} := by ext; simp; tauto
  rw [← heq] at hd hm he
  obtain ⟨G,heG,hdG,hmG,hfG⟩ := fill_factor (isOpen_ball.sdiff isClosed_singleton)
    (show a ∈ ball (0:ℂ) 1 \ {s} from ⟨ha,has⟩) hd hm hh (hf.mono sdiff_subset) he
  obtain ⟨ψ,heψ,hdψ,hmψ,hfψ⟩ := fill_factor isOpen_ball hs hdG hmG hh hf hfG
  refine ⟨ψ, ?_,hdψ,hmψ,hfψ⟩
  rw [← heq]
  exact (heψ.mono sdiff_subset).trans heG

/-- Use the unique marked fibers to identify the two filled values. -/
theorem marked_lift {a s : ℂ} {μ : ℝ} {g h f : ℂ → ℂ}
    (ha : a ∈ ball 0 1) (hs : s ∈ ball 0 1) (has : a ≠ s)
    (hd : DifferentiableOn ℂ g (ball 0 1 \ {a,s}))
    (hm : MapsTo g (ball 0 1 \ {a,s}) (ball 0 1))
    (hh : ContinuousOn h (ball 0 1)) (hf : ContinuousOn f (ball 0 1))
    (he : EqOn (h ∘ g) f (ball 0 1 \ {a,s})) (ha₀ : f a = 0) (hs₁ : f s = 1)
    (hh₀ : ∀ z ∈ ball 0 1, h z = 0 → z = -(μ:ℂ))
    (hh₁ : ∀ z ∈ ball 0 1, h z = 1 → z = (μ:ℂ)) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) (ball 0 1) ∧
      EqOn (h ∘ ψ) f (ball 0 1) ∧ ψ a = -(μ:ℂ) ∧ ψ s = (μ:ℂ) := by
  obtain ⟨ψ,_,hψ,mψ,eψ⟩ := extend_two_punctures ha hs has hd hm hh hf he
  exact ⟨ψ,hψ,mψ,eψ, hh₀ _ (mψ ha) ((eψ ha).trans ha₀), hh₁ _ (mψ hs) ((eψ hs).trans hs₁)⟩

/-- A continuous lift through a holomorphic map with nonzero derivative is holomorphic. -/
theorem differentiableOn_continuous_lift {U : Set ℂ} {g h f : ℂ → ℂ}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hf : DifferentiableOn ℂ f U)
    (hh : ∀ z ∈ U, DifferentiableAt ℂ h (g z))
    (hn : ∀ z ∈ U, deriv h (g z) ≠ 0) (he : EqOn (h ∘ g) f U) :
    DifferentiableOn ℂ g U := by
  intro z hz
  have hzU := hU.mem_nhds hz
  exact (HasDerivAt.of_comp_left (hg.continuousAt hzU) (hh z hz).hasDerivAt
    (hf.differentiableAt hzU).hasDerivAt (hn z hz)
    (he.eventuallyEq_of_mem hzU)).differentiableAt.differentiableWithinAt

end Goldberg.TwoPoint
