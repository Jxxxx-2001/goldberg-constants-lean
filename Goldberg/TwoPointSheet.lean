import Mathlib.Topology.Homotopy.Lifting

open Set Function

namespace Goldberg.TwoPoint

set_option backward.isDefEq.respectTransparency.types false in
/-- For an arbitrary covering, a loop belongs to the subgroup of one sheet exactly
when its monodromy fixes that sheet. -/
theorem fixes_sheet_iff_mem_range {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E,X)) (cov : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    cov.monodromyPerm x γ e = e ↔ γ ∈ (FundamentalGroup.mapOfEq p e.2).range := by
  constructor
  · intro h
    change cov.monodromy γ.asHom e = e at h
    refine ⟨.of ((cov.liftPathQuotient γ.asHom e).cast rfl (congrArg Subtype.val h.symm)), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast]
    erw [cov.map_liftPathQuotient]
    aesop
  · rintro ⟨δ,rfl⟩
    apply cov.monodromy_eq_of_map_eq δ.asHom
    aesop (add simp FundamentalGroup.mapOfEq_apply)

/-- If a subgroup is conjugate into the subgroup based at one sheet, select the
sheet reached by monodromy along the conjugating loop to obtain actual inclusion. -/
theorem conjugate_range_changes_sheet {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E,X)) (cov : IsCoveringMap p) {x : X} (H : Subgroup (FundamentalGroup X x))
    (e : p ⁻¹' {x}) (τ : FundamentalGroup X x)
    (hconj : ∀ γ ∈ H, τ⁻¹ * γ * τ ∈ (FundamentalGroup.mapOfEq p e.2).range) :
    ∃ e' : p ⁻¹' {x}, H ≤ (FundamentalGroup.mapOfEq p e'.2).range := by
  let ρ := cov.monodromyPerm x
  let e' := ρ τ e
  refine ⟨e', fun γ hγ => (fixes_sheet_iff_mem_range p cov e' γ).mp ?_⟩
  have hfix := (fixes_sheet_iff_mem_range p cov e _).mpr (hconj γ hγ)
  have heq := congrArg (ρ τ) hfix
  change ρ γ (ρ τ e) = ρ τ e
  change ρ τ (ρ (τ⁻¹ * γ * τ) e) = ρ τ e at heq
  simpa [map_mul, map_inv, Equiv.Perm.mul_apply] using heq

end Goldberg.TwoPoint
