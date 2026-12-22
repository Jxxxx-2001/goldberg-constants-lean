import Goldberg.Variation.Surgery

open Filter Asymptotics
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace Goldberg.Surgery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infinitesimal disk automorphism. -/
def fieldB (β z : ℂ) : ℂ := β - conj β * z ^ 2

theorem fieldB_tangent {z : ℂ} (hz : ‖z‖ = 1) (β : ℂ) :
    (z * conj (fieldB β z)).re = 0 := by
  have hu : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  have h : z * conj (fieldB β z) = z * conj β - conj (z * conj β) := by
    simp only [fieldB, map_sub, map_mul, map_pow, Complex.conj_conj]
    calc
      _ = z * conj β - conj z * β * (z * conj z) := by ring
      _ = _ := by rw [hu, mul_one]
  rw [h, Complex.sub_re, Complex.conj_re, sub_self]

theorem fieldB_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (β : ℂ) : ‖fieldB β z‖ ≤ 2 * ‖β‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_conj, two_mul]
  exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) _

/-- Exact Pythagorean identity for a radial factor plus a tangent vector. -/
theorem tangent_sq {z w : ℂ} (hz : ‖z‖ = 1) (hw : (z * conj w).re = 0) (r : ℝ) :
    ‖r • z + w‖ ^ 2 = r ^ 2 + ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hz, Complex.normSq_eq_norm_sq,
    mul_assoc (r : ℂ) z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
  ring

theorem contract {t M : ℝ} (ht : t ≠ 0) (hs : (1 + M ^ 2) ^ 2 * t ^ 2 < 1)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : (z * conj w).re = 0) (hb : ‖w‖ ≤ M * |t|) :
    ‖(1 - (1 + M ^ 2) * t ^ 2) • z + w‖ < 1 := by
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [tangent_sq hz hw]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, sq_abs] at h1
  have h2 := mul_lt_mul_of_pos_right hs (sq_pos_of_ne_zero ht)
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg t)]

theorem contract_eventually (M : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z w : ℂ, ‖z‖ = 1 → (z * conj w).re = 0 →
      ‖w‖ ≤ M * |t| → ‖(1 - (1 + M ^ 2) * t ^ 2) • z + w‖ < 1 := by
  have hc : ContinuousAt (fun t : ℝ => (1 + M ^ 2) ^ 2 * t ^ 2) 0 := by fun_prop
  have hs := hc.tendsto.eventually_lt_const (u := 1) (by simp)
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with t ht h
  exact fun _ _ => contract ht h

/-- A negative Laurent trace and its reflected trace on the outer boundary. -/
theorem reflection_tangent {z : ℂ} (hz : ‖z‖ = 1) (u : ℂ) :
    (z * conj (-u + z ^ 2 * conj u)).re = 0 := by
  have h : -u + z ^ 2 * conj u = fieldB (-u) z := by
    simp only [fieldB, map_neg]
    ring
  rw [h]
  exact fieldB_tangent hz _

/-- The bound for the full perturbation, valid also in the exterior piece. -/
def M₀ (β : ℂ) (q : E) : ℝ := 2 * ‖β‖ + 2 * (‖q‖ + 1)

omit [NormedSpace ℝ E] in
theorem perturbation_norm {β z : ℂ} {t : ℝ} {q v : E}
    (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ (‖q‖ + 1) * |t|) {w : ℂ} (hw : ‖w‖ ≤ 2 * ‖v‖) :
    ‖t • fieldB β z + w‖ ≤ M₀ β q * |t| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left (fieldB_bound hz β) (abs_nonneg t)
  unfold M₀
  linarith

/-- Outer parametrization on the whole exterior piece. -/
def exterior (β : ℂ) (q : E) (O : ℂ → E →L[ℝ] ℂ) (v : ℝ → E) (x : ℝ × ℂ) : ℂ :=
  (1 - (1 + M₀ β q ^ 2) * x.1 ^ 2) • x.2 +
    (x.1 • fieldB β x.2 + O x.2 (v x.1))

/-- One punctured interval works simultaneously on the entire unit circle. -/
theorem exterior_contract (β : ℂ) {q : E} {v : ℝ → E}
    (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0) {O : ℂ → E →L[ℝ] ℂ}
    (ho : ∀ z : ℂ, ‖z‖ = 1 → ∀ x : E, ‖O z x‖ ≤ 2 * ‖x‖ ∧
      ∃ u : ℂ, O z x = -u + z ^ 2 * conj u) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z : ℂ, ‖z‖ = 1 → ‖exterior β q O v (t, z)‖ < 1 := by
  filter_upwards [contract_eventually (M₀ β q),
    (linear_bound hv hd).filter_mono nhdsWithin_le_nhds] with t ht h
  intro z hz
  obtain ⟨hb, u, hu⟩ := ho z hz (v t)
  apply ht z (t • fieldB β z + O z (v t)) hz
  · rw [hu, map_add, mul_add, Complex.add_re, reflection_tangent hz, add_zero,
      Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, fieldB_tangent hz]
    ring
  · exact perturbation_norm hz.le (by simpa using h) hb

/-- Uniform convergence up to the outer circle follows from the extension estimate. -/
theorem exterior_uniform {D : Set ℂ} (hD : ∀ z ∈ D, ‖z‖ ≤ 1)
    (β : ℂ) {q : E} {v : ℝ → E} (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0)
    {O : ℂ → E →L[ℝ] ℂ} (ho : ∀ z ∈ D, ∀ x : E, ‖O z x‖ ≤ 2 * ‖x‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ D, ‖exterior β q O v (t,z) - z‖ < ε := by
  let K : ℝ := 1 + M₀ β q ^ 2
  have hc : ContinuousAt (fun t : ℝ => |-(K * t ^ 2)| + M₀ β q * |t|) 0 := by fun_prop
  filter_upwards [linear_bound hv hd,
    hc.tendsto.eventually_lt_const (u := ε) (by simpa using hε)] with t ht hsmall
  intro z hz
  have hb := perturbation_norm (β := β) (t := t) (q := q)
    (hD z hz) (by simpa using ht) (ho z hz (v t))
  have he : exterior β q O v (t,z) - z =
      -(K * t ^ 2) • z + (t • fieldB β z + O z (v t)) := by
    simp only [exterior, K, sub_smul, one_smul, neg_smul]
    abel
  rw [he]
  apply lt_of_le_of_lt _ hsmall
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hD z hz)

end Goldberg.Surgery
