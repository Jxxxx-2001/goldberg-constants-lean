import Goldberg.Definitions.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Montel compactness on an open subset of the plane. Arbitrary compact
subsets are handled simultaneously in the compact-open topology. -/

noncomputable section
namespace Goldberg
open Set Filter Metric Complex
open scoped Topology

/-- The Cauchy estimate on a fixed neighborhood gives a common local modulus of
continuity, without a global bound near the boundary. -/
theorem normal_equicontinuous {D : Set ℂ} (hD : IsOpen D) (F : ℕ → ℂ → ℂ)
    (hh : ∀ n, DifferentiableOn ℂ (F n) D)
    (hb : ∀ z ∈ D, ∃ U ∈ 𝓝 z, ∃ C : ℝ, ∀ n, ∀ w ∈ U, ‖F n w‖ ≤ C) :
    Equicontinuous (fun n (z : D) => F n z) := by
  intro x
  obtain ⟨U,hU,C,hC⟩ := hb x x.property
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hD.mem_nhds x.property))
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 x (mem_of_mem_nhds hU))
  have hp : 0 < r / 2 := half_pos hr
  have hsub (y : ℂ) (hy : y ∈ ball (x:ℂ) (r/2)) :
      closedBall y (r/2) ⊆ U ∩ D := by
    intro w hw
    apply hs
    rw [mem_ball]
    linarith [dist_triangle w y x,mem_closedBall.mp hw,mem_ball.mp hy]
  have hd (n : ℕ) (y : ℂ) (hy : y ∈ ball (x:ℂ) (r/2)) :
      DifferentiableAt ℂ (F n) y := (hh n).differentiableAt
    (hD.mem_nhds (hsub y hy (mem_closedBall_self hp.le)).2)
  have hder (n : ℕ) (y : ℂ) (hy : y ∈ ball (x:ℂ) (r/2)) :
      ‖deriv (F n) y‖ ≤ C / (r/2) := by
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hp
      ((hh n).diffContOnCl_ball ((hsub y hy).trans inter_subset_right))
    exact fun w hw => hC n w (hsub y hy (sphere_subset_closedBall hw)).1
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have hm := div_nonneg hc hp.le
  have hp' : 0 < C / (r/2) + 1 := by linarith
  refine ⟨min (r/2) (ε / (C / (r/2) + 1)), lt_min hp (div_pos hε hp'), ?_⟩
  intro y hy n
  change dist (y:ℂ) (x:ℂ) < _ at hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have hu := (convex_ball (x:ℂ) (r/2)).norm_image_sub_le_of_norm_deriv_le
    (hd n) (hder n) (mem_ball_self hp) (mem_ball.mpr hy₁)
  rw [← dist_eq_norm, ← dist_eq_norm] at hu
  rw [dist_comm]
  have ht := (lt_div_iff₀ hp').mp hy₂
  linarith [dist_nonneg (x := (y:ℂ)) (y := (x:ℂ))]

/-- Compactness in the compact-open topology from pointwise compactness
and equicontinuity. -/
theorem normal_subseq {D : Set ℂ} (hD : IsOpen D) (F : ℕ → D → ℂ)
    (hF : Equicontinuous F) (hb : ∀ x : D, ∃ C : ℝ, ∀ n, ‖F n x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : C(D,ℂ)), StrictMono φ ∧
      TendstoLocallyUniformly (F ∘ φ) g atTop := by
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let T := closure (range F)
  have he : Equicontinuous ((↑) : T → D → ℂ) := by
    have h : (range F).Equicontinuous := equicontinuous_iff_range.mp hF
    exact h.closure
  have hk : IsCompact T := by
    choose B hB using hb
    have hc := isCompact_univ_pi (fun x : D => isCompact_closedBall (0 : ℂ) (B x))
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    rintro _ ⟨n,rfl⟩ x _
    exact mem_closedBall_zero_iff.mpr (hB x n)
  let S : Set C(D,ℂ) := {g | (g : D → ℂ) ∈ T}
  have hi : ContinuousMap.toFun '' S = T := by
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hg
      exact ⟨⟨g,he.continuous ⟨g,hg⟩⟩,hg,rfl⟩
  have hs : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S (hi.symm ▸ hk)
    (he.comp (fun g : S => ⟨g.val,g.property⟩))
  let G (n : ℕ) : C(D,ℂ) := ⟨F n, hF.continuous n⟩
  obtain ⟨g,_,φ,hφ,ht⟩ := hs.tendsto_subseq
    (show ∀ n, G n ∈ S from fun n => subset_closure (mem_range_self n))
  exact ⟨φ,g,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht⟩

theorem normal_family_on {D : Set ℂ} (hD : IsOpen D) (F : ℕ → ℂ → ℂ)
    (hh : ∀ n, DifferentiableOn ℂ (F n) D)
    (hb : ∀ z ∈ D, ∃ U ∈ 𝓝 z, ∃ C : ℝ, ∀ n, ∀ w ∈ U, ‖F n w‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ f D ∧
      TendstoLocallyUniformlyOn (F ∘ φ) f atTop D := by
  classical
  have hp (x : D) : ∃ C : ℝ, ∀ n, ‖F n x‖ ≤ C := by
    obtain ⟨_,hU,C,hC⟩ := hb x x.property
    exact ⟨C,fun n => hC n x (mem_of_mem_nhds hU)⟩
  obtain ⟨φ,g,hφ,ht⟩ := normal_subseq hD _ (normal_equicontinuous hD F hh hb) hp
  let f (z : ℂ) := if hz : z ∈ D then g ⟨z,hz⟩ else 0
  have ht' : TendstoLocallyUniformlyOn (F ∘ φ) f atTop D := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have hf : f ∘ ((↑) : D → ℂ) = (g : D → ℂ) := by
      ext1 z
      simp [f, z.property]
    rw [hf]
    exact ht
  exact ⟨φ,f,hφ,ht'.differentiableOn (Eventually.of_forall fun n => hh (φ n)) hD,ht'⟩

theorem normal_family (F : ℕ → ℂ → ℂ)
    (hh : ∀ n, DifferentiableOn ℂ (F n) disk)
    (hb : ∀ z ∈ disk, ∃ U ∈ 𝓝 z, ∃ C : ℝ, ∀ n, ∀ w ∈ U, ‖F n w‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ f disk ∧
      TendstoLocallyUniformlyOn (F ∘ φ) f atTop disk :=
  normal_family_on disk_open F hh hb

end Goldberg
