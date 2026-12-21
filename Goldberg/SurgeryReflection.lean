import Goldberg.SurgeryExterior
import Mathlib.Tactic.FieldSimp

open Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace Goldberg.Surgery

/-- Index n represents Fourier mode -(n+1). -/
def negativeSeries (a : ℕ → ℂ) (u : ℂ) : ℂ :=
  ∑' n : ℕ, a n * u ^ (n+1)

def reflectedRatio (c : ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  (ρ : ℂ) * z / (1 - conj c * z)

/-- Conjugation is applied to the value of the series at the conjugate argument. -/
def reflectedValue (c : ℂ) (ρ : ℝ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * conj (negativeSeries a (conj (reflectedRatio c ρ z)))

def outerSeries (c : ℂ) (ρ : ℝ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  -negativeSeries a (ρ / (z-c)) + reflectedValue c ρ a z

theorem ratio_den_ne {c z : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj c * z ≠ 0 := by
  have h : ‖conj c * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hc
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact (lt_irrefl _ h)

theorem ratio_inside {c z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (hz : ‖z‖ ≤ 1) : ‖reflectedRatio c ρ z‖ < 1 := by
  have hn : ‖conj c * z‖ ≤ ‖c‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have hd : ρ < ‖1 - conj c * z‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (conj c * z)
    rw [norm_one] at ht
    linarith
  rw [reflectedRatio, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ, div_lt_one (hρ.trans hd)]
  exact (mul_le_of_le_one_right hρ.le hz).trans_lt hd

theorem ratio_boundary {c z : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ = 1) (ρ : ℝ) :
    conj (reflectedRatio c ρ z) = (ρ : ℂ) / (z-c) := by
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [he] at hz
    exact hc.ne hz)
  have hd : 1 - c * conj z ≠ 0 := by
    simpa using ratio_den_ne (c := conj c) (z := conj z)
      (by simpa using hc) (by simpa using hz.le)
  have hu : conj z * z = 1 := by simp [Complex.conj_mul', hz]
  simp only [reflectedRatio, map_div₀, map_mul, map_sub, map_one,
    Complex.conj_ofReal, Complex.conj_conj]
  rw [div_eq_div_iff hd hzc]
  calc
    _ = (ρ : ℂ) * (conj z * z - c * conj z) := by ring
    _ = _ := by rw [hu]

theorem outerSeries_boundary {c z : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ = 1)
    (ρ : ℝ) (a : ℕ → ℂ) :
    outerSeries c ρ a z = -negativeSeries a (ρ / (z-c)) +
      z ^ 2 * conj (negativeSeries a (ρ / (z-c))) := by
  unfold outerSeries reflectedValue
  rw [ratio_boundary hc hz]

theorem outerSeries_tangent {c z : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ = 1)
    (ρ : ℝ) (a : ℕ → ℂ) : (z * conj (outerSeries c ρ a z)).re = 0 := by
  rw [outerSeries_boundary hc hz]
  exact reflection_tangent hz _

/-- Bound and absolute convergence on the closed disk from l¹ summability. -/
theorem negativeSeries_bound {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    Summable (fun n => a n * u ^ (n+1)) ∧ ‖negativeSeries a u‖ ≤ ∑' n, ‖a n‖ := by
  have h (n : ℕ) : ‖a n * u ^ (n+1)‖ ≤ ‖a n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  have hs := Summable.of_norm_bounded ha h
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h ha
  exact ⟨hs, (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h ha)⟩

/-- Exterior evaluation has norm at most twice the sum of the negative coefficients. -/
theorem outerSeries_bound {c z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (hz : ‖z‖ ≤ 1) (he : ρ ≤ ‖z-c‖)
    {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ‖outerSeries c ρ a z‖ ≤ 2 * ∑' n, ‖a n‖ := by
  have hn : ‖(ρ : ℂ) / (z-c)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      div_le_one (hρ.trans_le he)]
    exact he
  have hR : ‖conj (reflectedRatio c ρ z)‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact (ratio_inside hρ hr hz).le
  unfold outerSeries reflectedValue
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_pow, Complex.norm_conj, two_mul]
  apply add_le_add (negativeSeries_bound ha hn).2
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (negativeSeries_bound ha hR).2

def poleMode (A : ℂ) (ρ : ℝ) (n : ℕ) : ℂ := if n = 0 then A / ρ else 0

theorem negativeSeries_pole (A u : ℂ) (ρ : ℝ) :
    negativeSeries (poleMode A ρ) u = A / ρ * u := by
  unfold negativeSeries
  rw [tsum_eq_single 0]
  · simp [poleMode]
  · intro n hn
    simp [poleMode, hn]

/-- The mode A/ρ gives exactly the negative of the pole part of the velocity. -/
theorem outerSeries_pole {ρ : ℝ} (hρ : 0 < ρ) {c z : ℂ} (hc : ‖c‖ < 1)
    (hz : ‖z‖ ≤ 1) (hzc : z ≠ c) (A : ℂ) :
    outerSeries c ρ (poleMode A ρ) z =
      -(A / (z-c)) + conj A * z ^ 3 / (1 - conj c * z) := by
  have hn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hd := ratio_den_ne hc hz
  have he := sub_ne_zero.mpr hzc
  simp only [outerSeries, reflectedValue, negativeSeries_pole, map_mul,
    map_div₀, Complex.conj_ofReal, Complex.conj_conj, reflectedRatio]
  field_simp


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Point evaluations of the outer extension suffice for the boundary theorem.
No identity is assumed for the tangential component. -/
theorem boundary_from_modes {ρ : ℝ} {c : ℂ} (hρ : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (a : E → ℕ → ℂ) (ha : ∀ x, Summable (fun n => ‖a x n‖))
    (hn : ∀ x, (∑' n, ‖a x n‖) ≤ ‖x‖)
    {O : ℂ → E →L[ℝ] ℂ}
    (hO : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, O z x = outerSeries c ρ (a x) z)
    (z : ℂ) (hz : ‖z‖ = 1) (x : E) :
    ‖O z x‖ ≤ 2 * ‖x‖ ∧ ∃ u : ℂ, O z x = -u + z ^ 2 * conj u := by
  have he : ρ ≤ ‖z-c‖ := by
    have h := norm_sub_norm_le z c
    linarith
  rw [hO z hz x]
  constructor
  · exact (outerSeries_bound hρ hr hz.le he (ha x)).trans
      (mul_le_mul_of_nonneg_left (hn x) (by norm_num))
  · exact ⟨_, outerSeries_boundary (by linarith : ‖c‖ < 1) hz ρ (a x)⟩

/-- One contraction constant and one interval for the entire boundary. -/
theorem contract_from_modes {ρ : ℝ} {c : ℂ} (hρ : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (a : E → ℕ → ℂ) (ha : ∀ x, Summable (fun n => ‖a x n‖))
    (hn : ∀ x, (∑' n, ‖a x n‖) ≤ ‖x‖)
    {O : ℂ → E →L[ℝ] ℂ}
    (hO : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, O z x = outerSeries c ρ (a x) z)
    (β : ℂ) {q : E} {v : ℝ → E}
    (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z : ℂ, ‖z‖ = 1 → ‖exterior β q O v (t, z)‖ < 1 :=
  exterior_contract β hv hd (boundary_from_modes hρ hr a ha hn hO)

end Goldberg.Surgery
