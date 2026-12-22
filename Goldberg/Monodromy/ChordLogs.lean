import Goldberg.Monodromy.OuterLiftCell

/-! Logarithmic increments of the two petals. For the winding about one
mark, forget the other mark. The opposite arc and the chord are then
homotopic in a convex cell. Lifting a homotopy square preserves the
increment, with no choice of orientation-free winding convention. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint
open scoped unitInterval

variable {a s : ℂ} {x y : markedDisk a s}

namespace ChordLog

abbrev Punctured := ↥(({0} : Set ℂ)ᶜ)

def forget (a s : ℂ) (b : Bool) : C(markedDisk a s, Punctured) where
  toFun z := ⟨(z:ℂ) - pit a s b,sub_ne_zero.mpr (Cell.center_ne (b := b) z)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.sub continuous_const

/-- A logarithm lifted over the square has the same endpoint difference on
each horizontal loop. At the initial edge it may differ by a constant from
the original logarithm. -/
theorem transfer {b : Bool} {γ δ : Path x x} (h : Single γ b)
    (hh : (γ.map (forget a s b).continuous).Homotopic (δ.map (forget a s b).continuous)) :
    Single δ b := by
  obtain ⟨F⟩ := hh
  obtain ⟨l,hl,he,hp⟩ := h
  let : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace I :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  let f : C(I × I,ℂ) := ⟨fun t => (F t : ℂ),continuous_subtype_val.comp F.continuous⟩
  have hn (t) : f t ≠ 0 := (F t).property
  obtain ⟨L,⟨_,hL⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (Complex.exp_log (hn (0,0))) hn
  have hE (i t : I) : Complex.exp (L (i,t)) = (F (i,t):ℂ) := congrFun hL (i,t)
  have hc (i : I) : Continuous (fun t : I => L (i,t)) :=
    L.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' (t : I) : Continuous (fun i : I => L (i,t)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have hdiff := exp_sub_const (hc' 1) (hc' 0) (fun t => by
    rw [hE,hE,F.target,F.source]) 1 0
  have hinit := exp_sub_const (hc 0) hl (fun t => by
    rw [hE,he]
    change (F.eval 0 t : ℂ) = _
    rw [F.eval_zero]
    rfl) 1 0
  refine ⟨_,hc 1,?_,?_⟩
  · intro t
    rw [hE]
    change (F.eval 1 t : ℂ) = _
    rw [F.eval_one]
    rfl
  · rw [hdiff]
    linear_combination hinit + hp

/-- A shared convex chart containing no copy of the retained puncture
supplies the needed relative homotopy after projection. -/
theorem replace {b : Bool} {p q : Path x y} (B : Cell a s (!b)) (hne : a ≠ s)
    (hp : range p ⊆ B.patch) (hq : range q ⊆ B.patch) :
    (p.map (forget a s b).continuous).Homotopic (q.map (forget a s b).continuous) := by
  have hn : pit a s b ≠ pit a s (!b) := by
    cases b
    · exact hne.symm
    · exact hne
  have he : pit a s b ∉ B.carrier := by
    intro h
    have hm := (B.inside _ h hn).2
    apply hm
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  let f : C(B.carrier,Punctured) :=
    { toFun := fun z => ⟨z.val - pit a s b,sub_ne_zero.mpr (fun e => he (e ▸ z.property))⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.sub continuous_const }
  let X : B.carrier := ⟨(x:ℂ),hp p.source_mem_range⟩
  let Y : B.carrier := ⟨(y:ℂ),hp p.target_mem_range⟩
  let up (r : Path x y) (hr : range r ⊆ B.patch) : Path X Y :=
    { toFun := fun t => ⟨(r t:ℂ),hr (mem_range_self t)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp r.continuous
      source' := Subtype.ext (congrArg (fun z : markedDisk a s => (z : ℂ)) r.source)
      target' := Subtype.ext (congrArg (fun z : markedDisk a s => (z : ℂ)) r.target) }
  let : ContractibleSpace B.carrier := B.convex.contractibleSpace ⟨_,B.center⟩
  exact (SimplyConnectedSpace.paths_homotopic (up p hp) (up q hq)).map f

end ChordLog

/-- The two petals inherit the positive single turn of the outer loop about
their respective marks. This holds for any pair of convex cells. -/
theorem petals_single {B : ∀ b, Cell a s b} (hne : a ≠ s) (C : Path x x)
    (l : Path x y) (r d : Path y x) (hC : ∀ b, Single C b)
    (he : (l.trans r).Homotopic C) (hl : range l ⊆ (B true).patch)
    (hr : range r ⊆ (B false).patch)
    (hd : range d ⊆ (B true).patch ∩ (B false).patch) :
    Single (l.trans d) true ∧ Single (d.symm.trans r) false := by
  constructor
  · apply ChordLog.transfer (hC true)
    apply (he.symm.map (ChordLog.forget a s true)).trans
    rw [Path.map_trans,Path.map_trans]
    exact (Path.Homotopic.refl _).hcomp
      (ChordLog.replace (b := true) (B false) hne hr (hd.trans inter_subset_right))
  · apply ChordLog.transfer (hC false)
    apply (he.symm.map (ChordLog.forget a s false)).trans
    rw [Path.map_trans,Path.map_trans]
    exact (ChordLog.replace (b := false) (B true) hne hl
      (show range d.symm ⊆ (B true).patch by rw [Path.symm_range]; exact hd.trans inter_subset_left)
      ).hcomp (Path.Homotopic.refl _)

end Goldberg.Outer
