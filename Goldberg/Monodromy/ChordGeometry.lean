import Goldberg.Monodromy.ChordSlice
import Goldberg.Monodromy.ChordLogs

/-! Both meridians carry the prescribed positive increment. -/
noncomputable section
namespace Goldberg.Outer

theorem chordCut : ChordCut := by
  intro a s hne ha hs
  obtain ⟨w,B,y,l,r,d,hB,hl,hr,hd,he⟩ := sliced_circle hne ha hs
  obtain ⟨h₁,h₂⟩ := petals_single (B:=B) hne (outsideCircle ha hs w) l r d
    (outside_single ha hs w) he hl hr hd
  exact ⟨w,B,y,l,r,d,hB,hl,hr,hd,h₁,h₂,he⟩

theorem peripheral : PeripheralTrace := peripheral_of_cut chordCut

end Goldberg.Outer
