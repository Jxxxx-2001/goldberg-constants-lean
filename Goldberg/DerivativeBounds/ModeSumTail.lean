import Goldberg.DerivativeBounds.ModeSum

/-! Finite-square loss and the geometric remainder for a whole sign.
The same majorant justifies regrouping the original series before projection. -/
noncomputable section
namespace Goldberg.Annular

theorem Modes.norm_dproj_le {ι : Type} (X : Modes ι) {t : ℝ} {z : ℂ}
    (ht : 0 < t) (hz : ‖z‖ < t/2) :
    ‖X.dproj t z‖ ≤ X.mass/t := by
  have hs := X.summable_dproj ht hz
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  rw [Modes.mass,div_eq_mul_inv,← tsum_mul_right]
  apply hs.norm.tsum_le_tsum _ (X.absSum.mul_right t⁻¹)
  intro i
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_projectedMonomialDeriv_le ht hz.le (X.freq i)).trans
  rw [← one_div]
  apply div_le_div_of_nonneg_right _ ht.le
  apply projectionWeight_le_one (by positivity)
  field_simp; rfl

structure SideControl (X : ℕ → Modes (ℕ × ℕ)) (U C E s a b : ℝ) : Prop where
  hC : 0 < C
  hU : 0 < U
  hs : 0 < s
  hE : 0 < E
  decay : s*E/U < 1
  major : ∀ i : ℕ, (X i).mass ≤ amplitude C U a b (i+1) * s^(i+1) * E^(i+1)

namespace SideControl
variable {X : ℕ → Modes (ℕ × ℕ)} {U C E s a b : ℝ}
variable (h : SideControl X U C E s a b)
include h

theorem mass_tail {i : ℕ} (hi : 2 ≤ i) :
    (X i).mass ≤ C * (s*E/U)^(i+1) / ((i+1:ℕ):ℝ) := by
  apply (h.major i).trans_eq
  rw [amplitude,ite_eq_right (by omega),ite_eq_right (by omega),div_pow,mul_pow]
  ring

theorem summable_mass : Summable (fun i ↦ (X i).mass) := by
  have hz : 0 ≤ s*E/U := (div_pos (mul_pos h.hs h.hE) h.hU).le
  have hg := (summable_geometric_of_lt_one hz h.decay).mul_left C
  apply (summable_nat_add_iff 2).mp
  refine Summable.of_nonneg_of_le (fun i ↦ (X (i+2)).mass_nonneg) ?_
    ((summable_nat_add_iff 3).mpr hg)
  intro i
  have hC := h.hC
  exact (h.mass_tail (show 2 ≤ i+2 by omega)).trans
    (div_le_self (by positivity) (by norm_cast; omega))

theorem derivative_bound {t r R P S : ℝ} {z : ℂ}
    (N D : ℕ) (pos : Bool) (ht : 0 < t) (hz : ‖z‖ < t/2) (hN : 2 ≤ N)
    (hhead : ∀ i : ℕ, i < N →
      ‖(X i).dproj t z‖ ≤ amplitude C U a b (i+1) * s^(i+1) *
        (E^(i+1) - modeLoss r R P S t (i+1) D pos) / t) :
    ‖(Modes.blocks X h.summable_mass).dproj t z‖ ≤
      sideBound r R U t C P S E s N D pos a b := by
  have hz₀ : 0 ≤ s*E/U := (div_pos (mul_pos h.hs h.hE) h.hU).le
  let d (i : ℕ) := (X i).dproj t z
  have hd : ∀ n : ℕ, ‖d (n+N)‖ ≤ C * (s*E/U) ^ (N + 1 + n) / ((N + 1 + n : ℕ) * t) := by
    intro n
    rw [show N + 1 + n = n + N + 1 by omega,div_mul_eq_div_div]
    exact ((X (n+N)).norm_dproj_le ht hz).trans
      (div_le_div_of_nonneg_right (h.mass_tail (i := n+N) (by omega)) ht.le)
  have htail := projectedModeTailBound N (d := fun n ↦ d (n+N)) h.hC.le hz₀ h.decay ht hd
  have hd' : Summable d := (summable_nat_add_iff N).mp htail.1
  rw [Modes.dproj_blocks X _ ht hz]
  change ‖∑' i, d i‖ ≤ _
  rw [← hd'.sum_add_tsum_nat_add N]
  apply (norm_add_le _ _).trans
  apply add_le_add _ htail.2
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  exact hhead i (Finset.mem_range.mp hi)

end SideControl
end Goldberg.Annular
