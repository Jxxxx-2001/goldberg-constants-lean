import Goldberg.Definitions.Cover
import Goldberg.Monodromy.TwoPointCover
import Goldberg.Monodromy.TwoPointSheet

noncomputable section
open Set Function UpperHalfPlane
open scoped unitInterval
open BelgianChocolate.ModularLambdaRatio

namespace Goldberg.TwoPoint

/-- Natural projection of monodromy from an upstairs covering to a lower covering. -/
theorem monodromy_projects {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [TopologicalSpace X] {r : S → X} {p : E → X}
    (hr : IsCoveringMap r) (hp : IsCoveringMap p) (q : C(S,E)) (he : p ∘ q = r)
    {x : X} (e : r ⁻¹' {x}) (b : p ⁻¹' {x}) (hb : q e = b)
    (γ : Path.Homotopic.Quotient x x) :
    (hp.monodromy γ b : E) = q (hr.monodromy γ e) := by
  obtain ⟨γ⟩ := γ
  let Γ : C(I,S) := hr.liftPath γ e (γ.source.trans e.2.symm)
  have hΓ : r ∘ Γ = γ := hr.liftPath_lifts _ _ _
  have h₀ : Γ 0 = e := hr.liftPath_zero _ _ _
  apply hp.monodromy_eq_apply_one (Γ := q.comp Γ)
  · change (p ∘ q) ∘ Γ = _
    rw [he, hΓ]
  · change q (Γ 0) = _
    rw [h₀,hb]

/-- Basepoint-dependent deck label in the modular universal cover. -/
abbrev liftLabel {x : Omega} (e : lambdaPunctured ⁻¹' {x}) (γ : FundamentalGroup Omega x) :
    Deck := (lambdaPunctured_quotientCovering.fundamentalGroupToMulOpposite e γ).unop

/-- The punctured chart as a continuous map into the twice-punctured plane. -/
def candidateMap {μ : ℝ} {h : ℂ → ℂ} (hc : Canonical μ h) : C(punctures μ, Omega) :=
  ⟨hc.restricted, hc.cover.continuous⟩

theorem inclusion_of_deck {U : Set ℂ} {μ : ℝ} {h : ℂ → ℂ}
    (F : C(U, Omega)) (hc : Canonical μ h)
    (a₀ : U) (e : lambdaPunctured ⁻¹' {F a₀})
    (hle : ∀ γ ∈ (FundamentalGroup.map F a₀).range, liftLabel e γ ∈ H₂) :
    pointedRangeInclusion F (candidateMap hc) := by
  obtain ⟨q,hq,hformula⟩ := hc.uniformization
  let Q : C(ℍ, punctures μ) := ⟨q,hq.continuous⟩
  let p := candidateMap hc
  have hp : IsCoveringMap p := hc.cover
  have hcomp : p ∘ Q = lambdaPunctured := by
    funext z
    exact Subtype.ext (hformula z)
  let b : p ⁻¹' {F a₀} := ⟨Q e,(congrFun hcomp e).trans e.property⟩
  refine ⟨a₀,b.val,b.property,fun γ hγ => (fixes_sheet_iff_mem_range p hp b γ).mp ?_⟩
  apply Subtype.ext
  change (hp.monodromy γ.asHom b : punctures μ) = Q e
  rw [monodromy_projects lambdaPunctured_quotientCovering.isCoveringMap hp Q hcomp e b rfl,
    ← lambdaPunctured_quotientCovering.unop_fundamentalGroupToMulOpposite_smul]
  exact hq.map_smul (⟨liftLabel e γ, hle γ hγ⟩ : H₂) (e := e.val)

/-- Changing the point over the target conjugates *both* labels by the same deck element. -/
theorem change_sheet {x : Omega} (e : lambdaPunctured ⁻¹' {x}) (d : Deck)
    (γ : FundamentalGroup Omega x) :
    liftLabel (lambdaPunctured_quotientCovering.toPermFiber x d e) γ =
      d * liftLabel e γ * d⁻¹ := by
  unfold liftLabel
  rw [lambdaPunctured_quotientCovering.fundamentalGroupToMulOpposite_toPermFiber]
  rfl

/-- The modular input needed for the two-position lift is just a pair of peripheral
labels at a single sheet, up to a common conjugation. -/
theorem inclusion_of_generators {U : Set ℂ} {μ : ℝ} {h : ℂ → ℂ}
    (F : C(U, Omega)) (hc : Canonical μ h)
    (a₀ : U) (e : lambdaPunctured ⁻¹' {F a₀})
    (u v : FundamentalGroup Omega (F a₀)) (d : Deck)
    (hgen : (FundamentalGroup.map F a₀).range ≤ Subgroup.closure {u,v})
    (hu : d * liftLabel e u * d⁻¹ = zeroCuspDeck ^ 2)
    (hv : d * liftLabel e v * d⁻¹ = oneCuspDeck) :
    pointedRangeInclusion F (candidateMap hc) := by
  let e' := lambdaPunctured_quotientCovering.toPermFiber (F a₀) d e
  apply inclusion_of_deck F hc a₀ e'
  let P := H₂.op.comap (lambdaPunctured_quotientCovering.fundamentalGroupToMulOpposite e')
  have ht : Subgroup.closure {u,v} ≤ P := by
    apply (Subgroup.closure_le P).mpr
    intro γ hγ
    change liftLabel e' γ ∈ H₂
    dsimp only [e']
    rw [change_sheet]
    rcases hγ with rfl | hγ
    · rw [hu]
      exact double_zero_mem
    · obtain rfl : γ = v := hγ
      rw [hv]
      exact single_one_mem
  exact fun γ hγ => ht (hgen hγ)

end Goldberg.TwoPoint
