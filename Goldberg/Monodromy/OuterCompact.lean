import Goldberg.Definitions.Anchor
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Sequences

/-! From bounds on the outer annulus to local boundedness in the full disk. -/
noncomputable section
namespace Goldberg
open Metric Filter Set
open scoped Topology

def outerBand : Set ℂ := {z | 0.0255 < ‖z‖ ∧ ‖z‖ < 1}

theorem band_open : IsOpen outerBand :=
  by
    change IsOpen ({z : ℂ | 0.0255 < ‖z‖} ∩ {z : ℂ | ‖z‖ < 1})
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem band_subset : outerBand ⊆ disk := fun _ h => mem_disk.mpr h.2

theorem band_connected : IsPreconnected outerBand := by
  let F : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have he : outerBand = F '' (Ioo 0.0255 1 ×ˢ sphere (0:ℂ) 1) := by
    ext z
    constructor
    · rintro ⟨hl,hu⟩
      have hp : 0 < ‖z‖ := by linarith
      refine ⟨(‖z‖, ‖z‖⁻¹ • z),⟨⟨hl,hu⟩, mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
      · change ‖‖z‖⁻¹ • z‖ = 1
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
      · exact smul_inv_smul₀ hp.ne' z
    · rintro ⟨⟨r,w⟩,⟨⟨hl,hu⟩,hw⟩,rfl⟩
      change 0.0255 < r at hl
      change r < 1 at hu
      have hn : ‖r • w‖ = r := by
        rw [norm_smul_of_nonneg (by linarith : 0 ≤ r),mem_sphere_zero_iff_norm.mp hw,mul_one]
      change 0.0255 < ‖r • w‖ ∧ ‖r • w‖ < 1
      rwa [hn, and_iff_right hl]
  rw [he]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ) 1)).image F
    (continuous_fst.smul continuous_snd).continuousOn

theorem band_omits {f : ℂ → ℂ} (hr : radius f ≤ 0.0255) :
    MapsTo f outerBand ({0,1}ᶜ : Set ℂ) := by
  intro z hz hv
  exact hz.1.not_ge ((le_radius (show z ∈ marked f from ⟨band_subset hz,hv⟩)).trans hr)

theorem mid_in_band : sphere (0:ℂ) (1/2) ⊆ outerBand := by
  intro z hz
  change 0.0255 < ‖z‖ ∧ ‖z‖ < 1
  rw [mem_sphere_zero_iff_norm.mp hz]
  norm_num

def UniformBound (F : ℕ → ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ C : ℝ, ∀ n, ∀ w ∈ S, ‖F n w‖ ≤ C

theorem uniform_on_compact {F : ℕ → ℂ → ℂ} {S : Set ℂ} (hS : IsCompact S)
    (h : ∀ p ∈ S, ∃ V ∈ 𝓝 p, UniformBound F V) : UniformBound F S := by
  apply hS.induction_on (p := UniformBound F)
  · exact ⟨0, by simp⟩
  · rintro U V huv ⟨C,hC⟩
    exact ⟨C,fun n w hw => hC n w (huv hw)⟩
  · rintro U V ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨max C D,?_⟩
    rintro n w (hw|hw)
    · exact le_max_of_le_left (hC n w hw)
    · exact le_max_of_le_right (hD n w hw)
  · intro x hx
    obtain ⟨V,hV,hb⟩ := h x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hb⟩

theorem band_to_disk {F : ℕ → ℂ → ℂ} (hh : ∀ n, DifferentiableOn ℂ (F n) disk)
    (hb : ∀ p ∈ outerBand, ∃ V ∈ 𝓝 p, UniformBound F V) :
    ∀ p ∈ disk, ∃ V ∈ 𝓝 p, UniformBound F V := by
  intro p hp
  by_cases h : 0.0255 < ‖p‖
  · exact hb p ⟨h,mem_disk.mp hp⟩
  have hmem : p ∈ ball (0:ℂ) (1/2) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨C,hC⟩ := uniform_on_compact (F := F) (isCompact_sphere 0 (1/2))
    (fun z hz => hb z (mid_in_band hz))
  refine ⟨_, isOpen_ball.mem_nhds hmem, C, fun n z hz => ?_⟩
  have hsmall : closure (ball (0:ℂ) (1/2)) ⊆ disk := by
    rw [closure_ball _ (by norm_num)]
    exact closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball)
    ((hh n).mono hsmall).diffContOnCl _ (subset_closure hz)
  rw [frontier_ball _ (by norm_num)]
  exact hC n
end Goldberg
