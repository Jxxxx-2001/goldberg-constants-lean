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

end Goldberg.TwoPoint
