import Goldberg.Monodromy.OuterLiftCells
import Goldberg.Definitions.HurwitzHalf
import Goldberg.Definitions.HurwitzOutside

/-! Arc splitting and the common return path in the overlap of the two cells. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint
open scoped unitInterval

theorem split_arc {X : Type*} [TopologicalSpace X] {x : X} (C : Path x x)
    (u : I) :
    ∃ (l : Path x (C u)) (r : Path (C u) x),
      range l = C '' Icc 0 u ∧ range r = C '' Icc u 1 ∧
      (l.trans r).Homotopic C := by
  refine ⟨(C.subpath 0 u).cast C.source.symm rfl,
    (C.subpath u 1).cast rfl C.target.symm,?_,?_,?_⟩
  · rw [Path.cast_coe]
    exact C.range_subpath_of_le 0 u (unitInterval.nonneg u)
  · rw [Path.cast_coe]
    exact C.range_subpath_of_le u 1 (unitInterval.le_one u)
  · have h := (Path.Homotopic.subpath_trans_subpath C 0 u 1).pathCast
      C.source.symm C.target.symm
    rw [C.subpath_zero_one] at h
    exact h

variable {a s : ℂ}

def Sliced {x : markedDisk a s} (C : Path x x) : Prop :=
  ∃ (B : ∀ b, Cell a s b) (y : markedDisk a s) (l : Path x y) (r d : Path y x),
    (∀ z, ∃ i, z ∈ (B i).patch) ∧
    range l ⊆ (B true).patch ∧ range r ⊆ (B false).patch ∧
    range d ⊆ (B true).patch ∩ (B false).patch ∧
    (l.trans r).Homotopic C

theorem sliced_of_sides {x : markedDisk a s} (C : Path x x)
    (ha : a ∈ disk) (hs : s ∈ disk) (L : ℂ →L[ℝ] ℝ) (hL : L s < L a)
    (u : I) (hl : ∀ t ≤ u, L s < L (C t)) (hr : ∀ t ≥ u, L (C t) < L a) :
    Sliced C := by
  obtain ⟨B,hc,h₁,h₂⟩ := separating_cells ha hs L hL
  obtain ⟨l,r,el,er,he⟩ := split_arc C u
  have hleft : range l ⊆ (B true).patch := by
    rw [el]
    rintro _ ⟨t,ht,rfl⟩
    exact (h₁ _).mpr (hl t ht.2)
  have hright : range r ⊆ (B false).patch := by
    rw [er]
    rintro _ ⟨t,ht,rfl⟩
    exact (h₂ _).mpr (hr t ht.1)
  have hbase : ∀ i, C u ∈ (B i).patch := by
    intro i
    cases i
    · exact hright r.source_mem_range
    · exact hleft l.target_mem_range
  obtain ⟨p,_,hp⟩ := cell_tails B hc hbase
  exact ⟨B,_,l,r,p x,hc,hleft,hright,
    subset_inter (hp true x (hleft l.source_mem_range))
      (hp false x (hright r.target_mem_range)),he⟩

end Goldberg.Outer
