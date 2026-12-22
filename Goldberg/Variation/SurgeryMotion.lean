import Goldberg.Variation.SurgeryRoots
import Goldberg.Variation.SurgerySimple
import Goldberg.Variation.SurgeryTransfer
import Goldberg.Variation.GeometryVelocity

/-! From a deformed chart and an extended map to a variation with the exact
marked divisors. The input does not prescribe any of the moving points. -/
open Filter
open scoped Topology
noncomputable section
namespace Goldberg.Surgery

/-- Data to be constructed from the seam equation. The extension need only
exist for positive times. The chart itself is defined for both signs. -/
structure Deformation (f : ℂ → ℂ) (c : ℂ) (d : ℂ × ℂ) (D : Set ℂ)
    (φ : ℝ × ℂ → ℂ) : Prop where
  inside : D ⊆ disk
  exterior_nhds : ∀ p ∈ marked f, D ∈ 𝓝 p
  initial : ∀ p ∈ marked f, φ (0,p) = p
  realAnalytic : ∀ p ∈ marked f, AnalyticAt ℝ φ (0,p)
  differential : ∀ p ∈ marked f, HasFDerivAt φ (jac (Geometry.V p c d)) (0,p)
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ D, ‖φ (t,z) - z‖ < ε
  complexAnalytic : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ D, AnalyticAt ℂ (fun w => φ (t,w)) z
  extension : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ z ∈ D, φ (t,z) ∈ disk) ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ (∀ z ∈ D, g =ᶠ[𝓝 z] f ∘ (fun w => φ (t,w))) ∧
      ∀ z ∈ disk, z ∉ D → g z ≠ 0 ∧ g z ≠ 1

variable {f : ℂ → ℂ} {c a b s : ℂ} {d : ℂ × ℂ} {D : Set ℂ} {φ : ℝ × ℂ → ℂ}

theorem Deformation.simple (h : Deformation f c d D φ) {p : ℂ} (hp : p ∈ marked f) :
    ∃ w : ℝ → ℂ, w 0 = p ∧ HasDerivAt w (-Geometry.V p c d) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), SimpleLift D (fun z => φ (t,z)) p (w t) := by
  obtain ⟨w,hw,_,hd,_,he⟩ := moving_point (h.exterior_nhds p hp) (h.initial p hp)
    (h.realAnalytic p hp) (h.differential p hp) h.close
  have hwc : Tendsto w (𝓝 0) (𝓝 p) := by simpa [hw] using hd.continuousAt.tendsto
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ (fun z => φ (t,z)) (w t) := by
    filter_upwards [he,h.complexAnalytic] with t ht ht'
    exact (ht' _ ht.1).differentiableAt
  refine ⟨w,hw,hd,?_⟩
  filter_upwards [he, simple_branch (h.realAnalytic p hp) (h.differential p hp) hwc hc]
    with t ht hreg
  exact ⟨ht.1,ht.2.1,ht.2.2,hreg⟩

theorem Deformation.triple (h : Deformation f c d D φ) (hf : Triple f a b s) :
    ∃ A B S : ℝ → ℂ, A 0 = a ∧ B 0 = b ∧ S 0 = s ∧
      HasDerivAt A (-Geometry.V a c d) 0 ∧ HasDerivAt B (-Geometry.V b c d) 0 ∧
      HasDerivAt S (-Geometry.V s c d) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ g : ℂ → ℂ, Triple g (A t) (B t) (S t) := by
  obtain ⟨A,hA,dA,eA⟩ := h.simple (p := a) (hf.marked.mpr (by simp))
  obtain ⟨B,hB,dB,eB⟩ := h.simple (p := b) (hf.marked.mpr (by simp))
  obtain ⟨S,hS,dS,eS⟩ := h.simple (p := s) (hf.marked.mpr (by simp))
  refine ⟨A,B,S,hA,hB,hS,dA,dB,dS,?_⟩
  filter_upwards [h.extension, h.complexAnalytic.filter_mono nhdsWithin_le_nhds,
    eA.filter_mono nhdsWithin_le_nhds, eB.filter_mono nhdsWithin_le_nhds,
    eS.filter_mono nhdsWithin_le_nhds] with t ht hφ ha hb hs
  obtain ⟨hout,g,hg,he,havoid⟩ := ht
  exact ⟨g,triple_transfer hf hg h.inside hout hφ he havoid ha hb hs⟩

end Goldberg.Surgery
