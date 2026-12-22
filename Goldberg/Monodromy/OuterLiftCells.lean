import Goldberg.Monodromy.OuterLiftTurnsCell
import Goldberg.Monodromy.OuterLiftTopology
import Goldberg.Definitions.HurwitzCell

/-! A purely geometric sufficient condition for the two-position inclusion.
The two loops need no generation assumption. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint
set_option maxHeartbeats 700000

/-- Each petal is supported in a convex neighborhood of just one puncture.
The neighborhoods cover the disk with its marked points removed. -/
def TwoPetals : Prop :=
  ∀ {a s : ℂ}, a ≠ s → ∀ (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255),
    ∃ (w : strip) (B : ∀ b, Cell a s b)
      (γ : Bool → Path (circleBase ha hs w) (circleBase ha hs w)),
      (∀ y, ∃ i, y ∈ (B i).patch) ∧
      (∀ b, range (γ b) ⊆ (B b).patch) ∧ (∀ b, Single (γ b) b) ∧
      ((γ true).trans (γ false)).Homotopic (outsideCircle ha hs w)

theorem source_of_petals (h : TwoPetals) : SourcePeripheral := by
  intro a s hn ha hs
  obtain ⟨w,B,γ,hc,hg,ht,he⟩ := h hn ha hs
  let x := circleBase ha hs w
  obtain ⟨p,hp,hU⟩ := cell_tails B hc (x:=x) (fun i => hg i (γ i).source_mem_range)
  refine ⟨w,Cell.cls (γ true),Cell.cls (γ false),(B true).cusp (hg true) (ht true),
    (B false).cusp (hg false) (ht false),?_,?_⟩
  · apply CoverLoops.generated p (fun i => (B i).patch)
      (fun i => (B i).op.preimage continuous_subtype_val) hc hp hU
    intro i δ hδ
    exact (B i).generates (ht i) (hg i) _ (Subgroup.subset_closure
      (show Cell.cls (γ i) ∈ ({Cell.cls (γ true),Cell.cls (γ false)} :
        Set (FundamentalGroup (markedDisk a s) x)) by
          cases i <;> simp)) δ hδ
  · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr he)

theorem peripheral_of_petals (h : TwoPetals) : PeripheralTrace :=
  peripheral_of_source (source_of_petals h)

/-- The common chord cancels in the product of the two petals. -/
theorem chord_cancel {X : Type*} [TopologicalSpace X] {x y : X}
    (left : Path x y) (right : Path y x) (chord : Path y x) :
    ((left.trans chord).trans (chord.symm.trans right)).Homotopic (left.trans right) := by
  apply Path.Homotopic.Quotient.eq.mp
  open Path.Homotopic.Quotient in
    rw [mk_trans,mk_trans,mk_trans,mk_symm,trans_assoc,
      ←trans_assoc (mk chord),trans_symm,refl_trans,mk_trans]

/-- The only geometry needed is an oriented cut through the outer loop,
with the two marked points on opposite sides. -/
def ChordCut : Prop :=
  ∀ {a s : ℂ}, a ≠ s → ∀ (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255),
    ∃ (w : strip) (B : ∀ b, Cell a s b) (y : markedDisk a s)
      (l : Path (circleBase ha hs w) y) (r d : Path y (circleBase ha hs w)),
      (∀ z, ∃ i, z ∈ (B i).patch) ∧
      range l ⊆ (B true).patch ∧ range r ⊆ (B false).patch ∧
      range d ⊆ (B true).patch ∩ (B false).patch ∧
      Single (l.trans d) true ∧ Single (d.symm.trans r) false ∧
      (l.trans r).Homotopic (outsideCircle ha hs w)

theorem petals_of_cut (h : ChordCut) : TwoPetals := by
  intro a s hn ha hs
  obtain ⟨w,B,y,l,r,d,hc,hl,hr,hd,hu,hv,he⟩ := h hn ha hs
  refine ⟨w,B,fun b => if b then l.trans d else d.symm.trans r,hc,?_,?_,
    (chord_cancel l r d).trans he⟩
  · intro b
    cases b
    · change range (d.symm.trans r) ⊆ _
      rw [Path.trans_range,Path.symm_range]
      exact union_subset (hd.trans inter_subset_right) hr
    · change range (l.trans d) ⊆ _
      rw [Path.trans_range]
      exact union_subset hl (hd.trans inter_subset_left)
  · intro b
    cases b
    · exact hv
    · exact hu

theorem peripheral_of_cut (h : ChordCut) : PeripheralTrace :=
  peripheral_of_petals (petals_of_cut h)

end Goldberg.Outer
