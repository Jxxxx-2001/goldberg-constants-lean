import Goldberg.DerivativeBounds.CriticalIndex
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! The two-zero case. -/
namespace Goldberg.Critical

open Complex Filter Metric Set
open scoped Topology
noncomputable section

variable {f g : ℂ → ℂ} {a b s : ℂ} {r : ℝ}

/-- Existence of the required critical point needs no full argument
principle. If f' never vanishes in the disk then it has a continuous
logarithm and z f' has index one, contradicting its index two. -/
theorem split_exists (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hr : r < 0.026)
    (hab : a ≠ b) (hg : AnalyticOnNhd ℂ g (closedBall 0 0.026))
    (hf : ∀ z : ℂ, ‖z‖ < 1 → f z = (z-a)*(z-b)*exp (g z))
    (hbound : ∀ z : ℂ, ‖z‖ ≤ 0.026 → ‖deriv g z‖ < 34) (hs : deriv f s ≠ 0) :
    ∃ c : ℂ, ‖c‖ < r ∧ deriv f c = 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ s ∧
      ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖ := by
  let v : Fin 2 → ℂ := ![a,b]
  have hfact : Factored f g v := by
    intro z hz
    simpa [v, Fin.prod_univ_two] using hf z hz
  have hv : ∀ i, ‖v i‖ ≤ r := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have hT : (0.026 : ℝ) < 1 := by norm_num
  have hM : (0.026 : ℝ) * 34 < ((2 : ℕ) : ℝ) / 2 := by norm_num
  have hex : ∃ c : ℂ, ‖c‖ < 0.026 ∧ deriv f c = 0 := by
    by_contra! hn
    obtain ⟨R, hR, hR'⟩ := exists_between hr
    have hi := hfact.index (fun i ↦ (hv i).trans_lt hR) hR'.le hT hM hg hbound
    have hfr := (hfact.analytic hT hg).deriv
    have h0 := hasIndex_zero_of_nonvanishing (by norm_num : (0 : ℝ) < 0.026) hR'
      (hfr.continuousOn.mono ball_subset_closedBall) (fun z hz ↦ hn z (mem_ball_zero_iff.mp hz))
    have he := hi.unique ((hasIndex_id R).mul h0)
      (((norm_nonneg _).trans ha).trans_lt hR)
    norm_num at he
  obtain ⟨c, hc, hd⟩ := hex
  obtain ⟨hca, hcb, hineq⟩ := split_ineq hab hf (hc.trans hT)
    (hg c (mem_closedBall_zero_iff.mpr hc.le)).differentiableAt (hbound c hc.le) hd
  refine ⟨c, ?_, hd, hca, hcb, fun e ↦ hs (e ▸ hd), hineq⟩
  by_contra! hr'
  refine hfact.annulus hv hT hM hg hbound hr' hc.le ?_ hd
  intro i
  fin_cases i
  · exact hca
  · exact hcb

end
end Goldberg.Critical
