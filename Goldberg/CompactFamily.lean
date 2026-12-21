import Goldberg.LiftBound
import Goldberg.OuterCompact
import Goldberg.NormalFamily

/-! Normality of all admissible maps whose marked fibres stay in the small disk.
There is no bound on the two multiplicities, nor any boundary hypothesis. -/
noncomputable section
namespace Goldberg
open Set Metric Filter
open scoped Topology

theorem admissible_band_bound (F : ℕ → ℂ → ℂ)
    (hF : ∀ i, Admissible (F i)) (hr : ∀ i, radius (F i) ≤ 0.0255) :
    ∀ z ∈ outerBand, ∃ V ∈ 𝓝 z, UniformBound F V := by
  have hh : ∀ i, DifferentiableOn ℂ (F i) disk := by
    intro i
    obtain ⟨_,_,hd,_⟩ := hF i
    exact hd.holo
  refine lift_bound band_open band_connected F (fun i => (hh i).mono band_subset)
    (fun i => band_omits (hr i)) (isCompact_sphere 0 (1/2)) mid_in_band
    anchor_compact anchor_omits ?_
  intro i
  obtain ⟨_,_,hd,ha,hb,hne⟩ := hF i
  exact outer_anchor hd ha hb hne ((hr i).trans_lt (by norm_num)) (by norm_num)

theorem admissible_normal (F : ℕ → ℂ → ℂ)
    (hF : ∀ i, Admissible (F i)) (hr : ∀ i, radius (F i) ≤ 0.0255) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ f disk ∧
      TendstoLocallyUniformlyOn (F ∘ φ) f atTop disk := by
  have hh : ∀ i, DifferentiableOn ℂ (F i) disk := by
    intro i
    obtain ⟨_,_,hd,_⟩ := hF i
    exact hd.holo
  exact normal_family F hh (band_to_disk hh (admissible_band_bound F hF hr))

end Goldberg
