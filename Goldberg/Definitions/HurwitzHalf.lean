import Goldberg.Monodromy.OuterLiftCell

/-! The two half-planes of a separating functional give compatible
one-puncture charts with an open overlap along a chord. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint

theorem separating_cells {a s : ℂ} (ha : a ∈ disk) (hs : s ∈ disk)
    (L : ℂ →L[ℝ] ℝ) (hL : L s < L a) :
    ∃ B : ∀ b, Cell a s b,
      (∀ z, ∃ i, z ∈ (B i).patch) ∧
      (∀ z : markedDisk a s, z ∈ (B true).patch ↔ L s < L z) ∧
      (∀ z : markedDisk a s, z ∈ (B false).patch ↔ L z < L a) := by
  have hd : Convex ℝ disk := convex_ball _ _
  have hl : IsLinearMap ℝ L := ⟨L.map_add, L.map_smul⟩
  let U : Cell a s true :=
    { carrier := disk ∩ {z | L s < L z}
      op := disk_open.inter (isOpen_lt continuous_const L.continuous)
      convex := hd.inter (convex_halfSpace_gt hl _)
      center := ⟨ha,hL⟩
      inside := by
        intro z hz hn
        refine ⟨hz.1,?_⟩
        intro he
        rcases mem_insert_iff.mp he with e|e
        · exact hn e
        · exact (show L s < L z from hz.2).ne (congrArg L (show z = s from e).symm) }
  let V : Cell a s false :=
    { carrier := disk ∩ {z | L z < L a}
      op := disk_open.inter (isOpen_lt L.continuous continuous_const)
      convex := hd.inter (convex_halfSpace_lt hl _)
      center := ⟨hs,hL⟩
      inside := by
        intro z hz hn
        refine ⟨hz.1,?_⟩
        intro he
        rcases mem_insert_iff.mp he with e|e
        · exact (show L z < L a from hz.2).ne (congrArg L e)
        · exact hn e }
  let B : ∀ b, Cell a s b := fun b => Bool.rec V U b
  have hU (z : markedDisk a s) : z ∈ (B true).patch ↔ L s < L z :=
    ⟨fun h => h.2,fun h => ⟨z.property.1,h⟩⟩
  have hV (z : markedDisk a s) : z ∈ (B false).patch ↔ L z < L a :=
    ⟨fun h => h.2,fun h => ⟨z.property.1,h⟩⟩
  refine ⟨B,?_,hU,hV⟩
  intro z
  rcases lt_or_ge (L s) (L z) with h|h
  · exact ⟨true,(hU z).mpr h⟩
  · exact ⟨false,(hV z).mpr (h.trans_lt hL)⟩

end Goldberg.Outer
