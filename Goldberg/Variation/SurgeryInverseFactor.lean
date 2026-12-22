import Goldberg.Variation.SurgeryForcing

/-! Factor the inverse derivative into a finite pole and a function
holomorphic on the entire small disc. -/
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Goldberg.Surgery

theorem inverse_derivative_factor {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hpos : 0 < R) (hR : ‖c‖ + R < 1) (hf : DifferentiableOn ℂ f disk)
    (hd : ∀ w ∈ closedBall c R, w ≠ c → deriv f w ≠ 0) :
    ∃ (n : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball c R) ∧
      ∀ w ∈ ball c R, w ≠ c → deriv f w * (g w * (1 / (w-c)) ^ n) = 1 := by
  have ha : ∀ w ∈ ball c R, AnalyticAt ℂ (deriv f) w := by
    intro w hw
    have hm : w ∈ disk := by
      rw [mem_ball,dist_eq_norm] at hw
      exact mem_disk.mpr (by linarith [norm_le_norm_sub_add w c])
    exact (hf.analyticAt (disk_open.mem_nhds hm)).deriv
  have hn : ¬∀ᶠ w in 𝓝 c, deriv f w = 0 := by
    intro he
    have hne : ∀ᶠ w in 𝓝[≠] c, deriv f w ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds c hpos)] with w hw hz
      exact hd w hz hw
    obtain ⟨w,hw,hw'⟩ := (hne.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hw hw'
  obtain ⟨n,u,hu,huc,he⟩ :=
    (ha c (mem_ball_self hpos)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  let g := fun w : ℂ => if w = c then (u c)⁻¹ else (w-c)^n / deriv f w
  refine ⟨n,g,?_,?_⟩
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    by_cases hn' : w = c
    · subst w
      apply AnalyticAt.differentiableAt
      apply (hu.inv huc).congr
      filter_upwards [he,hu.continuousAt.eventually_ne huc] with x hx hn
      by_cases hxc : x = c
      · simp [g,hxc]
      rw [show g x = (x-c)^n / deriv f x from ite_eq_right hxc,hx,smul_eq_mul]
      have hz := pow_ne_zero n (sub_ne_zero.mpr hxc)
      field_simp
      exact inv_mul_cancel₀ hn
    · apply AnalyticAt.differentiableAt
      apply (((analyticAt_id.sub (analyticAt_const (v := c))).pow n).div
        (ha w hw) (hd w (ball_subset_closedBall hw) hn')).congr
      filter_upwards [eventually_ne_nhds hn'] with x hx
      simp [g,hx]
  · intro w hw hn
    have hx := hd w (ball_subset_closedBall hw) hn
    have hy := sub_ne_zero.mpr hn
    rw [show g w = (w-c)^n / deriv f w from ite_eq_right hn]
    field_simp
    rw [← mul_pow,one_div,mul_inv_cancel₀ hy,one_pow]

end Goldberg.Surgery
