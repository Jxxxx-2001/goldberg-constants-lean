import Goldberg.Variation.SurgeryReflection
import Goldberg.Definitions.Basic
import Mathlib.Analysis.Complex.AbsMax

open Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace Goldberg.Surgery

def collar (c : ℂ) (ρ : ℝ) : Set ℂ := disk \ closedBall c ρ

theorem collar_open (c : ℂ) (ρ : ℝ) : IsOpen (collar c ρ) :=
  disk_open.sdiff isClosed_closedBall

theorem closure_collar {c z : ℂ} {ρ : ℝ} (hz : z ∈ closure (collar c ρ)) :
    ‖z‖ ≤ 1 ∧ ρ ≤ ‖z-c‖ := by
  have h : closure (collar c ρ) ⊆ {w : ℂ | ‖w‖ ≤ 1} ∩ {w : ℂ | ρ ≤ ‖w-c‖} := by
    apply closure_minimal _ ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    intro w hw
    refine ⟨(mem_disk.mp hw.1).le, ?_⟩
    have h' := hw.2
    rw [mem_closedBall,dist_eq_norm,not_le] at h'
    exact h'.le
  exact h hz

theorem frontier_collar {c z : ℂ} {ρ : ℝ} (hz : z ∈ frontier (collar c ρ)) :
    ‖z‖ = 1 ∨ ‖z‖ ≤ ‖c‖ + ρ := by
  obtain ⟨h, _⟩ := closure_collar hz.1
  rcases h.eq_or_lt with he|hl
  · exact .inl he
  right
  have hx := hz.2
  rw [(collar_open c ρ).interior_eq] at hx
  have hzc : z ∈ closedBall c ρ := by
    by_contra he
    exact hx ⟨mem_disk.mpr hl,he⟩
  rw [mem_closedBall,dist_eq_norm] at hzc
  linarith [norm_le_norm_sub_add z c]

/-- Uniform closeness controls the inner boundary. Tangency and the radial
correction control the outer boundary. No assumption on the critical points
of the chart in the collar is imposed. -/
theorem collar_maps {c : ℂ} {ρ : ℝ} (hr : ‖c‖ + ρ < 1)
    {φ : ℝ × ℂ → ℂ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ z ∈ closure (collar c ρ), ‖φ (t,z)-z‖ < ε)
    (hb : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z : ℂ, ‖z‖ = 1 → ‖φ (t,z)‖ < 1)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DiffContOnCl ℂ (fun z => φ (t,z)) (collar c ρ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), MapsTo (fun z => φ (t,z)) (closure (collar c ρ)) disk := by
  filter_upwards [(hu _ (sub_pos.mpr hr)).filter_mono nhdsWithin_le_nhds,
    hb,hd.filter_mono nhdsWithin_le_nhds] with t ht hbd hdiff
  intro z hz
  have b : Bornology.IsBounded (collar c ρ) :=
    (isBounded_ball (x := (0:ℂ)) (r := 1)).subset sdiff_subset
  obtain ⟨x,hx,hxmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm b
    (closure_nonempty_iff.mp ⟨z,hz⟩) hdiff
  apply mem_disk.mpr
  refine lt_of_le_of_lt (hxmax hz) ?_
  change ‖φ (t,x)‖ < 1
  rcases frontier_collar hx with he|hle
  · exact hbd x he
  · linarith [norm_le_norm_sub_add (φ (t,x)) x,ht x hx.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From negative Fourier modes to the disk-valuedness of the exterior chart
on the entire closed collar. -/
theorem exterior_maps {ρ : ℝ} {c : ℂ} (hρ : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (a : E → ℕ → ℂ) (ha : ∀ x, Summable (fun n => ‖a x n‖))
    (hn : ∀ x, (∑' n, ‖a x n‖) ≤ ‖x‖)
    {O : ℂ → E →L[ℝ] ℂ}
    (hO : ∀ z : ℂ, ‖z‖ ≤ 1 → ρ ≤ ‖z-c‖ → ∀ x, O z x = outerSeries c ρ (a x) z)
    (β : ℂ) {q : E} {v : ℝ → E}
    (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0)
    (hcont : ∀ᶠ t in 𝓝 (0 : ℝ), DiffContOnCl ℂ (fun z => exterior β q O v (t,z)) (collar c ρ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), MapsTo (fun z => exterior β q O v (t,z)) (closure (collar c ρ)) disk := by
  apply collar_maps hr _ _ hcont
  · refine exterior_uniform (fun _ hz => (closure_collar hz).1) β hv hd ?_
    intro z hz x
    obtain ⟨h1,h2⟩ := closure_collar hz
    rw [hO z h1 h2]
    exact (outerSeries_bound hρ hr h1 h2 (ha x)).trans
      (mul_le_mul_of_nonneg_left (hn x) (by norm_num))
  · refine contract_from_modes hρ hr a ha hn ?_ β hv hd
    intro z hz
    exact hO z hz.le (by linarith [norm_sub_norm_le z c])

end Goldberg.Surgery
