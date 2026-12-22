import Goldberg.Variation.SurgeryModel
import Goldberg.Variation.SurgeryForcing

/-! Inner overlap estimates with both the time parameter and the trace
variable free. All points of the inner disc share one neighborhood. -/
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Goldberg.Surgery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℂ} {ρ r R : ℝ} {f g : ℂ → ℂ}

theorem chartValue_inner_range (hr : r < R) (hR : ‖c‖ + R < 1)
    (β : ℂ) (q : E) {L : ℂ → E →L[ℝ] ℂ}
    (hb : ∀ w ∈ ball c r, ∀ v : E, ‖L w v‖ ≤ 2 * ‖v‖) :
    ∀ᶠ x in 𝓝 ((0:ℝ),(0:E)), MapsTo (chartValue β q L x) (ball c r) disk := by
  let K := 1 + M₀ β q ^ 2
  let B : ℝ × E → ℝ := fun x =>
    |1 - K * x.1 ^ 2| * (‖c‖ + r) + (|x.1| * (2 * ‖β‖) + 2 * ‖x.2‖)
  have hc : Continuous B := by unfold B; fun_prop
  have h0 : B (0,0) < 1 := by simpa [B] using (by linarith : ‖c‖ + r < 1)
  filter_upwards [(hc.tendsto (0,0)).eventually_lt_const h0] with x hx
  intro w hw
  have hnorm : ‖w‖ ≤ ‖c‖ + r := by
    rw [mem_ball,dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w c]
  have hw' : ‖w‖ ≤ 1 := by linarith
  apply mem_disk.mpr
  refine lt_of_le_of_lt ?_ hx
  unfold chartValue exterior
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ (hb w hw x.2))))
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (fieldB_bound hw' β) (abs_nonneg _)

theorem chartValue_inner_holo (β : ℂ) (q : E) {L : ℂ → E →L[ℝ] ℂ}
    (hi : ∀ v : E, DifferentiableOn ℂ (fun w => L w v) (ball c r)) (x : ℝ × E) :
    DifferentiableOn ℂ (chartValue β q L x) (ball c r) := by
  unfold chartValue exterior fieldB
  simp only [Complex.real_smul]
  have h := hi x.2
  fun_prop

theorem inner_readout (hr : r < R) (hR : ‖c‖ + R < 1)
    (hf : DifferentiableOn ℂ f disk) (hg : DifferentiableOn ℂ g disk)
    (β : ℂ) (q : E) {L : ℂ → E →L[ℝ] ℂ}
    (hb : ∀ w ∈ ball c r, ∀ v : E, ‖L w v‖ ≤ 2 * ‖v‖)
    (hi : ∀ v : E, DifferentiableOn ℂ (fun w => L w v) (ball c r)) :
    ∀ᶠ x in 𝓝 ((0:ℝ),(0:E)), let u := chartValue β q L x
      DifferentiableOn ℂ (fun w => f (u w) + x.1 • g (u w)) (ball c r) := by
  filter_upwards [chartValue_inner_range hr hR β q hb] with x hx
  have hu := chartValue_inner_holo β q hi x
  simp only [Complex.real_smul]
  exact (hf.comp hu hx).add ((hg.comp hu hx).const_mul _)

theorem forcing_readout (hr : r < R) (hR : ‖c‖ + R < 1)
    (hf : DifferentiableOn ℂ f disk) (d : ℂ × ℂ) (q : E) {L : ℂ → E →L[ℝ] ℂ}
    (hb : ∀ w ∈ ball c r, ∀ v : E, ‖L w v‖ ≤ 2 * ‖v‖)
    (hi : ∀ v : E, DifferentiableOn ℂ (fun w => L w v) (ball c r)) :
    ∀ᶠ x in 𝓝 ((0:ℝ),(0:E)), let u := chartValue d.1 q L x
      DifferentiableOn ℂ (fun w => f (u w) + x.1 • forcing f c d.2 (u w)) (ball c r) :=
  inner_readout hr hR hf (forcing_holo hf c d.2).differentiableOn d.1 q hb hi

end Goldberg.Surgery
