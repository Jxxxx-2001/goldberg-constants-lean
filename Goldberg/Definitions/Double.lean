import Goldberg.Definitions.Cover
import Goldberg.Monodromy.TwoPointCover

/-! Monodromy for two marked positions. -/
noncomputable section
namespace Goldberg
open Set
variable {μ : ℝ} {h f : ℂ → ℂ} {a s : ℂ}

theorem Triple.omits (hf : Triple f a a s) :
    MapsTo f (TwoPoint.markedDisk a s) TwoPoint.targetPlane := by
  intro z hz he
  have hz' : z ∈ Goldberg.marked f := ⟨hz.1,he⟩
  apply hz.2
  rcases hf.marked.mp hz' with h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

def Triple.puncturedMap (hf : Triple f a a s) :=
  TwoPoint.restricted f ((Data.holo hf).continuousOn.mono sdiff_subset) hf.omits

def Inclusion (hc : Canonical μ h) : Prop :=
  ∀ {f : ℂ → ℂ} {a s : ℂ} (hf : Triple f a a s), radius f ≤ 0.0255 →
    TwoPoint.pointedRangeInclusion hf.puncturedMap hc.data.puncturedMap

theorem double_rigidity (hc : Canonical μ h) (hi : Inclusion hc)
    (hf : Triple f a a s) (hr : radius f ≤ 0.0255) :
    μ ≤ radius f ∧ (radius f = μ → Rotated f h) := by
  have h0 : ∀ z ∈ disk, h z = 0 → z = -(μ:ℂ) := by
    intro z hz he
    simpa using ((Data.mem_zero hc.data).mpr ⟨hz,he⟩)
  have h1 : ∀ z ∈ disk, h z = 1 → z = (μ:ℂ) := by
    intro z hz he
    simpa using ((Data.mem_one hc.data).mpr ⟨hz,he⟩)
  rw [hf.radius_eq,max_self]
  exact TwoPoint.radius_rigidity_of_range hc.pos hc.lt_one hf.at_a.1 hf.at_s.1
    (Data.holo hf) (Data.holo hc.data) hf.at_a.2 hf.at_s.2 h0 h1
    hc.data.at_a.2 hc.data.at_s.2 hf.omits hc.data.omits hc.cover (hi hf hr)

end Goldberg
