import Goldberg.Variation.SurgeryTraceData

/-! Scalar holomorphic composition and division by the fixed derivative
are separate operations. Only the latter depends on the function being
deformed. -/
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Goldberg.Surgery.TraceSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℂ} {ρ r : ℝ} {f : ℂ → ℂ}
variable (T : TraceSpace E c ρ r)

def Composition (g : ℂ → ℂ) : Prop :=
  ∃ G : E → E, AnalyticAt ℝ G T.z ∧
    ∀ᶠ u in 𝓝 T.z, ∀ w ∈ overlap c ρ r, T.e w (G u) = g (T.e w u)

def Compositions (U : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → T.Composition g

def InverseDerivative (f : ℂ → ℂ) : Prop :=
  ∃ D : E →L[ℝ] E, ∀ v w, w ∈ overlap c ρ r → deriv f w * T.e w (D v) = T.e w v

theorem substitutions_of_compositions (hc : T.Compositions disk)
    (hi : T.InverseDerivative f) : T.Substitutions f := by
  intro g hg
  obtain ⟨G,hG,he⟩ := hc g hg
  obtain ⟨D,hD⟩ := hi
  refine ⟨D ∘ G,(D.analyticAt _).comp hG,?_⟩
  unfold Substitution
  filter_upwards [he] with u hu
  intro w hw
  exact (hD (G u) w hw).trans (hu w hw)

theorem composition_value {g : ℂ → ℂ} (hg : T.Composition g) :
    ∃ u : E, ∀ w ∈ overlap c ρ r, T.e w u = g w := by
  obtain ⟨G,_,he⟩ := hg
  refine ⟨G T.z,fun w hw => ?_⟩
  exact (he.self_of_nhds w hw).trans (congrArg g (T.coord w hw))

end Goldberg.Surgery.TraceSpace
