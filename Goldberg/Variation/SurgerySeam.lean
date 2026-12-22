import Goldberg.Variation.Surgery

open Filter Asymptotics
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace Goldberg.Surgery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem seam_deriv {z : E} {F G : E → E} (K : ℝ) (B : E) {I O : E →L[ℝ] E}
    (hIO : I - O = .id ℝ E)
    (hf : HasFDerivAt F (.id ℝ E) z) (hg : DifferentiableAt ℝ G z) :
    HasFDerivAt (seam K z B I O F G) (jac (G z)) (0, 0) := by
  have hi := traceMap_deriv K z B I
  have ho := traceMap_deriv K z B O
  have hF (L : E →L[ℝ] E) : HasFDerivAt F (.id ℝ E) (traceMap K z B L (0, 0)) :=
    by simpa using hf
  have hG : DifferentiableAt ℝ G (traceMap K z B I (0, 0)) := by simpa using hg
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : E)))
  have h := (((hF I).comp _ hi).add (ht.smul (hG.hasFDerivAt.comp _ hi))).sub
    ((hF O).comp _ ho)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro x
  have hx : I x.2 - O x.2 = x.2 := DFunLike.congr_fun hIO x.2
  simp
  conv_lhs => rw [← hx]
  abel

/-- Analytic seam correction. Neither the time derivative nor its uniform norm bound
is assumed, and the contraction K may be chosen before any small-time restriction. -/
theorem seam_solution [CompleteSpace E] {z : E} {F G : E → E} (K : ℝ) (B : E) {I O : E →L[ℝ] E}
    (hIO : I - O = .id ℝ E) (hf : AnalyticAt ℝ F z) (hg : AnalyticAt ℝ G z)
    (hdf : HasFDerivAt F (.id ℝ E) z) :
    ∃ v : ℝ → E, v 0 = 0 ∧ AnalyticAt ℝ v 0 ∧ HasDerivAt v (-(G z)) 0 ∧
      ((fun t : ℝ => v t + t • G z) =O[𝓝 0] fun t => t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ‖v t‖ ≤ (‖G z‖ + 1) * |t| ∧
        F (traceMap K z B I (t, v t)) + t • G (traceMap K z B I (t, v t)) =
          F (traceMap K z B O (t, v t)) := by
  obtain ⟨v, hv, ha, hd, he, _⟩ := solve (seam_analytic K B I O hf hg)
    (seam_deriv K B hIO hdf hg.differentiableAt)
  refine ⟨v, hv, ha, hd, ?_, ?_⟩
  · simpa [hv] using quadratic ha hd
  filter_upwards [linear_bound hv hd, he] with t ht ht'
  exact ⟨by simpa using ht, by simpa [seam, sub_eq_zero] using ht'⟩

end Goldberg.Surgery
