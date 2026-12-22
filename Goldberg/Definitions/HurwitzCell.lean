import Goldberg.Definitions.HurwitzShrink
import Goldberg.Monodromy.OuterLiftCell

/-! Meridians in a convex one-puncture chart, and compatible paths
for a two-chart cover, including the intersection of the two charts. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint

variable {a s : ℂ} {b : Bool} {x y : markedDisk a s}

theorem Cell.cusp (B : Cell a s b) {x : markedDisk a s} {γ : Path x x}
    (hp : Set.range γ ⊆ B.patch) (hg : Single γ b) : SourceCusp b (.of (.mk γ)) := by
  apply sourceCusp_of_single hg
  intro t k hk hk'
  refine B.inside _ (B.radial (hp (mem_range_self t)) hk.le hk') ?_
  have hn := Cell.center_ne (b := b) (γ t)
  exact fun h => (smul_ne_zero hk.ne' (sub_ne_zero.mpr hn))
    (add_left_cancel (h.trans (add_zero _).symm))

private theorem lift_in_cell (B : Cell a s b) (hx : x ∈ B.patch) :
    ∃ u : B.logs, B.down u = x := by
  have he := Complex.exp_log (sub_ne_zero.mpr (Cell.center_ne (b := b) x))
  have hu : Complex.log ((x:ℂ) - pit a s b) ∈ B.logs := by
    change pit a s b + Complex.exp _ ∈ B.carrier
    rw [he,add_sub_cancel]
    exact hx
  refine ⟨⟨_,hu⟩,Subtype.ext ?_⟩
  change pit a s b + Complex.exp _ = _
  rw [he,add_sub_cancel]

private theorem cell_connected (B : Cell a s b) (hx : x ∈ B.patch) (hy : y ∈ B.patch) :
    ∃ p : Path x y, ∀ t, p t ∈ B.patch := by
  obtain ⟨u,hu⟩ := lift_in_cell B hx
  obtain ⟨v,hv⟩ := lift_in_cell B hy
  let p := PathConnectedSpace.somePath u v
  exact ⟨(p.map B.down_cont).cast hu.symm hv.symm,fun t => (p t).property⟩

private theorem cell_subset_path (B : Cell a s b) {U : Set ℂ}
    (ho : IsOpen U) (hv : Convex ℝ U) (hs : U ⊆ B.carrier)
    (hx : (x:ℂ) ∈ U) (hy : (y:ℂ) ∈ U) :
    ∃ p : Path x y, ∀ t, (p t:ℂ) ∈ U := by
  by_cases hc : pit a s b ∈ U
  · let D : Cell a s b := ⟨U,ho,hv,hc,fun w hw => B.inside w (hs hw)⟩
    exact cell_connected D hx hy
  · have hj := (hv.isPathConnected ⟨_,hx⟩).joinedIn _ hx _ hy
    let p := hj.somePath
    have hp (t) : p t ∈ U := hj.somePath_mem t
    have hm (t) : p t ∈ markedDisk a s :=
      B.inside _ (hs (hp t)) (fun e => hc (e ▸ hp t))
    let q : Path x y :=
      { toFun := fun t => ⟨p t,hm t⟩
        continuous_toFun := p.continuous.subtype_mk hm
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact ⟨q,hp⟩

theorem cell_tails (B : ∀ b, Cell a s b)
    (hc : ∀ y : markedDisk a s, ∃ i, y ∈ (B i).patch)
    {x : markedDisk a s} (hx : ∀ i, x ∈ (B i).patch) :
    ∃ p : ∀ y, Path x y, p x = .refl x ∧
      ∀ i y, y ∈ (B i).patch → Set.range (p y) ⊆ (B i).patch := by
  classical
  have hp (y : markedDisk a s) :
      ∃ p : Path x y, (∀ h : y = x, p.cast rfl h.symm = .refl x) ∧
        ∀ i, y ∈ (B i).patch → Set.range p ⊆ (B i).patch := by
    by_cases he : y = x
    · subst y
      refine ⟨Path.refl x,fun _ => rfl,?_⟩
      rintro i hi _ ⟨_,rfl⟩
      exact hi
    let I := {i : Bool // y ∈ (B i).patch}
    let U := ⋂ i : I, (B i.val).carrier
    obtain ⟨i,hi⟩ := hc y
    have ho : IsOpen U := isOpen_iInter_of_finite fun i => (B i.val).op
    have hv : Convex ℝ U := convex_iInter fun i => (B i.val).convex
    have hs : U ⊆ (B i).carrier := iInter_subset _ (⟨i,hi⟩ : I)
    have hx' : (x:ℂ) ∈ U := mem_iInter.mpr fun j => hx j.val
    have hy' : (y:ℂ) ∈ U := mem_iInter.mpr fun j => j.property
    obtain ⟨p,hm⟩ := cell_subset_path (B i) ho hv hs hx' hy'
    refine ⟨p,fun h => (he h).elim,?_⟩
    rintro j hj _ ⟨t,rfl⟩
    exact mem_iInter.mp (hm t) (⟨j,hj⟩ : I)
  choose p he hm using hp
  exact ⟨p,he x rfl,fun i y => hm y i⟩

end Goldberg.Outer
