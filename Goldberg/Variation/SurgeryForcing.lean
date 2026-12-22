import Goldberg.Definitions.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.IsolatedZeros

open Filter Set Metric
open scoped Topology
noncomputable section
namespace Goldberg.Surgery

/-- Analytic forcing for the inner piece, including its value at the critical point. -/
def forcing (f : ℂ → ℂ) (c A z : ℂ) : ℂ := A * dslope (deriv f) c z

variable {f : ℂ → ℂ} {a b s c z : ℂ}

theorem forcing_holo (hf : DifferentiableOn ℂ f disk) (c A : ℂ) :
    AnalyticOnNhd ℂ (forcing f c A) disk := by
  intro w hw
  exact analyticAt_const.mul (((hf.analyticAt (disk_open.mem_nhds hw)).deriv).dslope c)

theorem forcing_eq (hc : deriv f c = 0) (hz : z ≠ c) (A : ℂ) :
    forcing f c A z = A * deriv f z / (z-c) := by
  rw [forcing,dslope_of_ne _ hz,slope_def_field,hc,sub_zero,mul_div_assoc]

theorem forcing_normalized (hc : deriv f c = 0) (hz : z ≠ c) (hd : deriv f z ≠ 0)
    (A : ℂ) : forcing f c A z / deriv f z = A / (z-c) := by
  rw [forcing_eq hc hz,div_right_comm,mul_div_cancel_right₀ _ hd]

/-- On a sufficiently small punctured disc the inverse derivative exists,
and the whole closed disc avoids both marked fibres. -/
theorem forcing_radius (hf : Triple f a b s) (hc : c ∈ disk) (hm : c ∉ marked f) :
    ∃ R : ℝ, 0 < R ∧ ‖c‖ + R < 1 ∧
      (∀ z ∈ closedBall c R, f z ∉ ({0,1} : Set ℂ)) ∧
      (∀ z ∈ closedBall c R, z ≠ c → deriv f z ≠ 0) := by
  have ha : AnalyticOnNhd ℂ (deriv f) disk :=
    fun _ hz => ((Data.holo hf).analyticAt (disk_open.mem_nhds hz)).deriv
  have hd : ∀ᶠ z in 𝓝[≠] c, deriv f z ≠ 0 := by
    rcases (ha c hc).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have he := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
        (fun _ _ => analyticAt_const) (convex_ball (0:ℂ) 1).isPreconnected hc h
      exact (hf.simple_one (he hf.at_s.1)).elim
    exact h
  have hn : ∀ᶠ z in 𝓝 c, f z ∉ ({0,1} : Set ℂ) := by
    have h0 : f c ∉ ({0,1} : Set ℂ) := by
      intro e
      exact hm ⟨hc,by simpa only [mem_insert_iff,mem_singleton_iff] using e⟩
    exact ((Data.holo hf).continuousOn.continuousAt (disk_open.mem_nhds hc)).eventually
      (((finite_singleton (1:ℂ)).insert 0).isClosed.isOpen_compl.mem_nhds h0)
  have hnear := hn.and (eventually_nhdsWithin_iff.mp hd)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min hr (sub_pos.mpr (mem_disk.mp hc)))
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hR'
  exact ⟨R,hR,by linarith, fun _ hz => (he ((mem_closedBall.mp hz).trans_lt hr₁)).1,
    fun _ hz => (he ((mem_closedBall.mp hz).trans_lt hr₁)).2⟩

end Goldberg.Surgery
