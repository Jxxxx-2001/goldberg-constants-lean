import Goldberg.Monodromy.OuterLiftRealized

/-! In the two-position case it suffices to identify the peripheral product with
the projected exterior loop. Its trace bound has no further hypothesis. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus

variable {f : ℂ → ℂ} {a s : ℂ}

def outsideBase (hf : Triple f a a s) (hr : radius f ≤ 0.0255) (w : strip) :
    markedDisk a s := by
  have hw : ‖Complex.exp w‖ ∈ Ioo 0.0255 1 := w.property
  refine ⟨Complex.exp w,mem_disk.mpr hw.2,fun he => hw.1.not_ge ?_⟩
  apply le_trans _ hr
  apply le_radius
  apply hf.marked.mpr
  rcases he with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

def PeripheralProduct : Prop :=
  ∀ {f : ℂ → ℂ} {a s : ℂ} (hf : Triple f a a s) (hr : radius f ≤ 0.0255),
    ∃ (w : strip)
      (α β : Path (hf.puncturedMap (outsideBase hf hr w)) (hf.puncturedMap (outsideBase hf hr w))),
      HasPeripheralLabel α zeroCuspDeck ∧ HasPeripheralLabel β oneCuspDeck ∧
      (FundamentalGroup.map hf.puncturedMap (outsideBase hf hr w)).range ≤
        Subgroup.closure {classOf α ^ 2, classOf β} ∧
      classOf β * classOf α ^ 2 = classOf ((exterior (Data.holo hf) hr).loop w)

theorem peripheral_of_product (h : PeripheralProduct) : PeripheralTrace := by
  intro f a s hf hr
  obtain ⟨w,α,β,hz,ho,hgen,he⟩ := h hf hr
  refine ⟨outsideBase hf hr w,α,β,hz,ho,hgen,?_⟩
  exact (congrArg SmallTrace he).mpr ((exterior (Data.holo hf) hr).smallTrace w)

end Goldberg.Outer
