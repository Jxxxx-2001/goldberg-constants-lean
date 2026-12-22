import Goldberg.Covering.CandidateSeam
import Goldberg.Covering.CandidateQuotient
import Goldberg.Covering.CandidateFillSchwarz

/-! Holomorphic gluing over every wall and every translate. The cell
coordinate only needs continuity at the walls. -/
noncomputable section
open Set UpperHalfPlane Filter Topology
open scoped Manifold
namespace Goldberg.Candidate

theorem region_closed : IsClosed region := by
  have he : region = ⋂ b : Bool, {z | |axis b z| ≤ width b} := by
    ext; simp [region]
  rw [he]
  exact isClosed_iInter fun b => isClosed_le (continuous_axis b).abs continuous_const

namespace CellChart
variable {μ : ℝ} {P : ℍ → ℂ} (h : CellChart μ P)
include h

theorem translate_analytic {z : ℍ} {g : Deck} (hg : g ∈ H₂)
    (ha : AnalyticAt ℂ (extend P ∘ ofComplex) ((g • z : ℍ):ℂ)) :
    AnalyticAt ℂ (extend P ∘ ofComplex) (z:ℂ) := by
  simpa only [h.extend_smul hg,Function.comp_def] using
    analyticAt_deck_comp (extend P) g z ha

theorem analytic_inner (ha : ∀ z ∈ inner, AnalyticAt ℂ (P ∘ ofComplex) (z:ℂ))
    {z : ℍ} (hz : z ∈ inner) :
    AnalyticAt ℂ (extend P ∘ ofComplex) (z:ℂ) := by
  apply (ha z hz).congr
  filter_upwards [(tendsto_ofComplex z).eventually (inner_open.mem_nhds hz)] with x hx
  exact (h.extend_on_region (inner_sub hx)).symm

theorem translate_continuous (hc : ContinuousOn P region) {g : Deck} (hg : g ∈ H₂) :
    ContinuousOn (extend P) (region ∪ (fun w : ℍ => g • w) ⁻¹' region) := by
  have hgl : Continuous (fun w : ℍ => g • w) :=
    (chartCover H₂).continuous_const_smul (⟨g,hg⟩ : H₂)
  have hreg := hc.congr h.extend_on_region
  have htr : ContinuousOn (extend P ∘ (fun w : ℍ => g • w))
      ((fun w : ℍ => g • w) ⁻¹' region) := hreg.comp hgl.continuousOn fun _ hw => hw
  exact hreg.union_of_isClosed
    (htr.congr (fun w _ => (h.extend_smul hg w).symm)) region_closed
    (region_closed.preimage hgl)

theorem analytic_region (hc : ContinuousOn P region)
    (ha : ∀ z ∈ inner, AnalyticAt ℂ (P ∘ ofComplex) (z:ℂ))
    {z : ℍ} (hz : z ∈ region) :
    AnalyticAt ℂ (extend P ∘ ofComplex) (z:ℂ) := by
  by_cases hi : z ∈ inner
  · exact h.analytic_inner ha hi
  obtain ⟨b,hb⟩ := wall_exists hz hi
  obtain ⟨k,hk,he⟩ := wall_index hb
  let g := (side b)^k
  let U := {w : ℍ | axis b w ≠ axis b z → w ∈ inner ∨ g • w ∈ inner}
  have hU : U ∈ 𝓝 z := adjacent hb hk he
  have hsub : U ⊆ region ∪ (fun w : ℍ => g • w) ⁻¹' region := by
    intro w hw
    by_cases hx : axis b w = axis b z
    · exact Or.inl (wall_region (by rw [hx,hb] : |axis b w| = width b))
    exact (hw hx).imp (fun hi => inner_sub hi) (fun hi => inner_sub hi)
  have hg : g ∈ H₂ := side_power_mem b k
  refine CandidateFill.analyticAt_of_continuousOn_half_axis b (extend P) hU
    ((h.translate_continuous hc hg).mono hsub) ?_
  intro w hw hne
  rcases hw hne with hi | hi
  · exact h.analytic_inner ha hi
  · exact h.translate_analytic hg (h.analytic_inner ha hi)

theorem mdiff (hc : ContinuousOn P region)
    (ha : ∀ z ∈ inner, AnalyticAt ℂ (P ∘ ofComplex) (z:ℂ)) : MDiff (extend P) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  exact (h.translate_analytic (reduction_mem z) (h.analytic_region hc ha (rep_mem z))).differentiableAt

theorem canonical (hc : ContinuousOn P region)
    (ha : ∀ z ∈ inner, AnalyticAt ℂ (P ∘ ofComplex) (z:ℂ))
    (hμ : 0 < μ) (h1 : μ < 1) : ∃ H, Canonical μ H :=
  h.canonical_of_md hμ h1 (h.mdiff hc ha)

end CellChart
end Goldberg.Candidate
