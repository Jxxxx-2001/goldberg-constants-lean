import Goldberg.Monodromy.OuterLiftPeripheral
import Mathlib.Topology.Subpath

/-! A generation lemma for open covers with compatible connecting paths.
Only the surjectivity part of van Kampen is required here. -/
noncomputable section
namespace Goldberg.Outer
open Set
open scoped unitInterval
set_option maxHeartbeats 700000
namespace CoverLoops
variable {X : Type*} [TopologicalSpace X] {x : X} (p : ∀ y : X, Path x y)
open Path.Homotopic.Quotient

def based {y z : X} (q : Path y z) : FundamentalGroup X x :=
  .of (.mk ((p y).trans (q.trans (p z).symm)))

theorem based_cast {y z u v : X} (q : Path y z) (hu : u = y) (hv : v = z) :
    based p (q.cast hu hv) = based p q := by subst u; subst v; rfl

theorem based_self {y : X} : based p (Path.refl y) = 1 := by
  unfold based
  rw [mk_trans,mk_trans,mk_refl,mk_symm,refl_trans,trans_symm]
  rfl

theorem based_loop (hp : p x = .refl x) (q : Path x x) :
    based p q = .of (.mk q) := by
  unfold based
  rw [hp,mk_trans,mk_trans,mk_refl,Path.refl_symm,mk_refl,refl_trans,trans_refl]

theorem based_subpath (q : Path x x) (a b c : I) :
    based p (q.subpath b c) * based p (q.subpath a b) = based p (q.subpath a c) := by
  rw [FundamentalGroup.mul_def]
  simp only [based,mk_trans,mk_symm]
  rw [trans_assoc,trans_assoc,←trans_assoc (mk (p (q b))).symm,
    symm_trans,refl_trans,←trans_assoc (mk (q.subpath a b)),
    Path.Homotopic.mk_subpath_trans_mk_subpath]

theorem generated {ι : Type*} (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (hc : ∀ y, ∃ i, y ∈ U i) (hp : p x = .refl x)
    (hU : ∀ i y, y ∈ U i → range (p y) ⊆ U i)
    (G : Subgroup (FundamentalGroup X x))
    (h : ∀ i (q : Path x x), range q ⊆ U i → FundamentalGroup.fromPath (.mk q) ∈ G) :
    ∀ γ, γ ∈ G := by
  rintro ⟨⟨q⟩⟩
  change FundamentalGroup.fromPath (.mk q) ∈ G
  obtain ⟨t,h₀,ht,⟨n,hn⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => q ⁻¹' U i) (fun i => (hu i).preimage q.continuous)
    (fun y _ => mem_iUnion.mpr (hc (q y)))
  have hd (m : ℕ) : based p (q.subpath (t 0) (t m)) ∈ G := by
    induction m with
    | zero => rw [Path.subpath_self,based_self]; exact G.one_mem
    | succ m ih =>
      obtain ⟨i,hi⟩ := hsub m
      have hs : range (q.subpath (t m) (t (m+1))) ⊆ U i := by
        rw [q.range_subpath_of_le _ _ (ht (Nat.le_succ m))]
        exact image_subset_iff.mpr hi
      rw [←based_subpath p q _ (t m)]
      refine G.mul_mem ?_ ih
      apply h i
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      exact union_subset (hU i _ (hs (Path.source_mem_range _)))
        (union_subset hs (hU i _ (hs (Path.target_mem_range _))))
  have he := hd n
  rw [h₀,hn n le_rfl,q.subpath_zero_one,based_cast,based_loop p hp] at he
  exact he

end CoverLoops
end Goldberg.Outer
