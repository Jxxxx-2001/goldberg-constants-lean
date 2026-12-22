import Goldberg.Variation.SurgeryExterior

open Filter Metric
open scoped Topology
noncomputable section
namespace Goldberg.Surgery

/-- A positive minimum on a compact set prevents the perturbation f + t g
from taking any fixed forbidden value. No bound on f outside the set is needed. -/
theorem avoid_value {s : Set ℂ} {f g : ℂ → ℂ} {b : ℂ}
    (hs : IsCompact s) (hne : s.Nonempty)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hb : ∀ z ∈ s, f z ≠ b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ s, f z + t • g z ≠ b := by
  let m : ℂ → ℝ := fun z => ‖f z - b‖ / (‖g z‖ + 1)
  have hpos (z : ℂ) : 0 < ‖g z‖ + 1 := by positivity
  have hm : ContinuousOn m s :=
    (hf.sub continuousOn_const).norm.div (hg.norm.add continuousOn_const)
      (fun z _ => (hpos z).ne')
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hm
  have hxpos : 0 < m x :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hb x hx))) (hpos x)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hxpos] with t ht
  intro z hz he
  have ht' : |t| < m x := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  have hmz : |t| * (‖g z‖ + 1) < ‖f z - b‖ :=
    (lt_div_iff₀ (hpos z)).mp (ht'.trans_le (hmin hz))
  have heq : f z - b = -(t • g z) := by rw [← he]; abel
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs] at hmz
  linarith [abs_nonneg t]

theorem avoid_finite {s T : Set ℂ} {f g : ℂ → ℂ}
    (hs : IsCompact s) (hne : s.Nonempty) (hT : T.Finite)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hb : ∀ z ∈ s, f z ∉ T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ s, f z + t • g z ∉ T := by
  let _ := hT.fintype
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b : T, ∀ z ∈ s, f z + t • g z ≠ b := by
    apply eventually_all.mpr
    intro b
    exact avoid_value hs hne hf hg (fun z hz e => hb z hz (e.symm ▸ b.property))
  filter_upwards [he] with t ht
  intro z hz h
  exact ht ⟨_, h⟩ z hz rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same radial and linear terms occur on both sides of the seam.
Here I denotes evaluation of the inner extension. -/
def innerTrace (β : ℂ) (q : E) (I : ℂ → E →L[ℝ] ℂ) (v : ℝ → E) (t : ℝ) (z : ℂ) : ℂ :=
  exterior β q I v (t,z)

/-- A fixed enlarged disk works for all points of the original closed disk. -/
theorem inner_range {c : ℂ} {ρ r : ℝ} (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (β : ℂ) {q : E} {v : ℝ → E} (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0)
    {I : ℂ → E →L[ℝ] ℂ}
    (hI : ∀ z ∈ closedBall c ρ, ∀ x : E, ‖I z x‖ ≤ 2 * ‖x‖) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closedBall c ρ, innerTrace β q I v t z ∈ closedBall c r := by
  have hD : ∀ z ∈ closedBall c ρ, ‖z‖ ≤ 1 := by
    intro z hz
    have hd' := mem_closedBall.mp hz
    rw [dist_eq_norm] at hd'
    linarith [norm_le_norm_sub_add z c]
  filter_upwards [exterior_uniform hD β hv hd hI (r-ρ) (sub_pos.mpr hρ)] with t ht
  intro z hz
  have h : dist (innerTrace β q I v t z) z < r-ρ := by
    rw [dist_eq_norm]
    exact ht z hz
  apply mem_closedBall.mpr
  exact (dist_triangle _ z _).trans (by linarith [mem_closedBall.mp hz])

/-- Once the enlarged disk avoids the marked fibres, the perturbed inner
piece does too, simultaneously for all marked values. -/
theorem inner_avoids {c : ℂ} {ρ r : ℝ} (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (β : ℂ) {q : E} {v : ℝ → E} (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0)
    {I : ℂ → E →L[ℝ] ℂ}
    (hI : ∀ z ∈ closedBall c ρ, ∀ x : E, ‖I z x‖ ≤ 2 * ‖x‖)
    {T : Set ℂ} (hT : T.Finite) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hg : ContinuousOn g (closedBall c r))
    (hb : ∀ z ∈ closedBall c r, f z ∉ T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closedBall c ρ,
      f (innerTrace β q I v t z) + t • g (innerTrace β q I v t z) ∉ T := by
  have hne : (closedBall c r).Nonempty :=
    ⟨c, mem_closedBall_self (hp.trans hρ).le⟩
  filter_upwards [inner_range hρ hr β hv hd hI,
    avoid_finite (isCompact_closedBall c r) hne hT hf hg hb] with t ht he
  exact fun z hz => he _ (ht z hz)

end Goldberg.Surgery
