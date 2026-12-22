import Goldberg.DerivativeBounds.NodeSeries

/-! Exact sampling on one residue class and its two-sided tail bound. -/
noncomputable section
namespace Goldberg.Node

def aliases (c : ℤ → ℝ) (n : ℤ) := ∑' k : ℤ, c (5*k+n)

theorem aliases_eq (c : ℤ → ℝ) (n : ℤ) :
    (∑' j : ℤ, if 5 ∣ j-n then c j else 0) = aliases c n := by
  let f := fun j : ℤ => if 5 ∣ j-n then c j else 0
  let g := fun k : ℤ => 5*k+n
  have hi : Function.Injective g := by
    intro j k h
    dsimp [g] at h
    omega
  have hs : Function.support f ⊆ Set.range g := by
    intro j hj
    by_cases h : 5 ∣ j-n
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,by dsimp [g]; omega⟩
    · exact (hj (by simp [f,h])).elim
  change (∑' j, f j) = _
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro k
  simp [g,f]

theorem aliases_le {c : ℤ → ℝ} {w : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hc : ∀ k : ℤ, |c k| ≤ 66*w^k.natAbs) {n : ℤ} (hn : n.natAbs ≤ 2) :
    |aliases c n - c n| ≤ 66*(w^(5+n).toNat + w^(5-n).toNat)/(1-w^5) := by
  have hf : Summable (fun k : ℤ => c (5*k+n)) :=
    (summable_coeff hw hw' hc).comp_injective (i := fun k : ℤ => 5*k+n)
      (by intro x y h; dsimp at h; omega)
  let pos := fun j : ℕ => c (5*((j:ℤ)+1)+n)
  let neg := fun j : ℕ => c (5*(-((j:ℤ)+1))+n)
  have hp (j : ℕ) : ‖pos j‖ ≤ 66*w^(5*j+(5+n).toNat) := by
    rw [Real.norm_eq_abs]
    dsimp [pos]
    rw [show 5*j+(5+n).toNat = (5*((j:ℤ)+1)+n).natAbs by omega]
    exact hc _
  have hm (j : ℕ) : ‖neg j‖ ≤ 66*w^(5*j+(5-n).toNat) := by
    rw [Real.norm_eq_abs]
    dsimp [neg]
    rw [show 5*j+(5-n).toNat = (5*(-((j:ℤ)+1))+n).natAbs by omega]
    exact hc _
  have eq : aliases c n - c n = (∑' j, pos j) + (∑' j, neg j) := by
    unfold aliases pos neg
    rw [tsum_split hf,mul_zero,zero_add,add_assoc,add_sub_cancel_left]
  rw [eq,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  rw [mul_add,add_div]
  exact add_le_add (geom_tail hw hw' _ _ _ (by decide) hp)
    (geom_tail hw hw' _ _ _ (by decide) hm)

end Goldberg.Node
