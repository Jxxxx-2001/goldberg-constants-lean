import Mathlib.Analysis.Calculus.Deriv.Pow
import Goldberg.SurgeryExterior

open Filter Asymptotics
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace Goldberg.Surgery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- The implicit theorem gives local uniqueness. Uniform closeness to the identity on
D excludes every other root there. No regularity of the boundary of D is needed. -/
theorem moving_point {D : Set ℂ} {p V : ℂ} {φ : ℝ × ℂ → ℂ}
    (hp : D ∈ 𝓝 p) (h0 : φ (0,p) = p)
    (ha : AnalyticAt ℝ φ (0,p)) (hd : HasFDerivAt φ (jac V) (0,p))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ D, ‖φ (t,z) - z‖ < ε) :
    ∃ w : ℝ → ℂ, w 0 = p ∧ AnalyticAt ℝ w 0 ∧ HasDerivAt w (-V) 0 ∧
      ((fun t : ℝ => w t - p + t • V) =O[𝓝 0] fun t => t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ D ∧ φ (t, w t) = p ∧
        ∀ z ∈ D, φ (t,z) = p → w t = z := by
  obtain ⟨w, hw, hwa, hwd, hwe, huniq⟩ := solve ha hd
  have hwc : Tendsto w (𝓝 0) (𝓝 p) := by simpa [hw] using hwd.continuousAt.tendsto
  refine ⟨w, hw, hwa, hwd, ?_, ?_⟩
  · simpa [hw] using quadratic hwa hwd
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp huniq
  filter_upwards [hwc.eventually (show ∀ᶠ z in 𝓝 p, z ∈ D from hp), hwe, hu ε hε, Metric.ball_mem_nhds (0 : ℝ) hε]
    with t ht ht' hu' hδ
  refine ⟨ht, ht'.trans h0, ?_⟩
  intro z hz he
  have hz' := hu' z hz
  rw [he, ← dist_eq_norm, dist_comm] at hz'
  have hdist : dist (t,z) ((0 : ℝ),p) < ε := by
    rw [Prod.dist_eq]
    exact max_lt hδ hz'
  exact (hball hdist).mp (he.trans h0.symm)

/-- Recover the full differential from two slices. In applications the vertical slice
is exactly the identity at time zero, and the horizontal slice is evaluated at p. -/
theorem differential_of_slices {φ : ℝ × ℂ → ℂ} {p V : ℂ}
    (hd : DifferentiableAt ℝ φ (0,p)) (hz : ∀ z : ℂ, φ (0,z) = z)
    (ht : HasDerivAt (fun t => φ (t,p)) V 0) :
    HasFDerivAt φ (jac V) (0,p) := by
  let L := fderiv ℝ φ (0,p)
  have hL : HasFDerivAt φ L (0,p) := hd.hasFDerivAt
  have hs := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) p (0 : ℝ))
  have hv := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
  have h1 : L (1,0) = V := by
    simpa using (hL.comp 0 hs).hasDerivAt.unique ht
  have h2 (z : ℂ) : L (0,z) = z := by
    have hi : HasFDerivAt (fun z => φ (0,z)) (.id ℝ ℂ) p := by
      simp only [hz]
      exact hasFDerivAt_id _
    simpa using DFunLike.congr_fun ((hL.comp p hv).unique hi) z
  have e : L = jac V := by
    apply ContinuousLinearMap.ext
    intro x
    rw [jac_apply, ← h1, ← h2 x.2, ← map_smul, ← map_add]
    simp
  rw [← e]
  exact hL

theorem exterior_time (β : ℂ) {q : E} {v : ℝ → E}
    (hd : HasDerivAt v (-q) 0) (O : ℂ → E →L[ℝ] ℂ) (p : ℂ) :
    HasDerivAt (fun t : ℝ => exterior β q O v (t,p)) (fieldB β p - O p q) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have hr := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((h.pow 2).const_mul (1 + M₀ β q ^ 2))).smul_const p
  have hO := (O p).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa [exterior, sub_eq_add_neg, Pi.add_def, Function.comp_def] using (hr.add ((h.smul_const (fieldB β p)).add hO))

def fieldV (β A c z : ℂ) : ℂ :=
  fieldB β z + A / (z-c) - conj A * z ^ 3 / (1 - conj c * z)

/-- The sign of the reflected mode comes from solving for the negative of q. -/
theorem exterior_jac (β A c : ℂ) {q : E} {v : ℝ → E}
    (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0) (O : ℂ → E →L[ℝ] ℂ) (p : ℂ)
    (hO : O p q = -(A / (p-c)) + conj A * p ^ 3 / (1 - conj c * p))
    (ha : AnalyticAt ℝ (exterior β q O v) (0,p)) :
    HasFDerivAt (exterior β q O v) (jac (fieldV β A c p)) (0,p) := by
  apply differential_of_slices ha.differentiableAt
  · intro z
    simp [exterior, hv]
  · have h := exterior_time β hd O p
    rw [hO] at h
    convert! h using 1
    unfold fieldV
    abel

/-- A marked point has precisely one preimage in the outer region.
The single-mode identity fixes the sign of the reflected contribution. -/
theorem exterior_moving_point {D : Set ℂ} {p : ℂ}
    (hD : ∀ z ∈ D, ‖z‖ ≤ 1) (hp : D ∈ 𝓝 p) (β A c : ℂ)
    {q : E} {v : ℝ → E} (hv : v 0 = 0) (hd : HasDerivAt v (-q) 0)
    {O : ℂ → E →L[ℝ] ℂ} (ho : ∀ z ∈ D, ∀ x : E, ‖O z x‖ ≤ 2 * ‖x‖)
    (hO : O p q = -(A / (p-c)) + conj A * p ^ 3 / (1 - conj c * p))
    (ha : AnalyticAt ℝ (exterior β q O v) (0,p)) :
    ∃ w : ℝ → ℂ, w 0 = p ∧ AnalyticAt ℝ w 0 ∧ HasDerivAt w (-fieldV β A c p) 0 ∧
      ((fun t : ℝ => w t - p + t • fieldV β A c p) =O[𝓝 0] fun t => t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ D ∧ exterior β q O v (t,w t) = p ∧
        ∀ z ∈ D, exterior β q O v (t,z) = p → w t = z := by
  refine moving_point hp ?_ ha (exterior_jac β A c hv hd O p hO ha)
    (exterior_uniform hD β hv hd ho)
  simp [exterior, hv]

/-- Assemble finitely many moving points on a common interval. Includes the
empty fibre. The chosen parametrization is a bijection on each nearby fibre. -/
theorem finite_fibre {P D : Set ℂ} (hP : P.Finite) (φ : ℝ × ℂ → ℂ)
    (V : ℂ → ℂ) (h0 : ∀ p ∈ P, φ (0,p) = p) (hp : ∀ p ∈ P, D ∈ 𝓝 p)
    (ha : ∀ p ∈ P, AnalyticAt ℝ φ (0,p))
    (hd : ∀ p ∈ P, HasFDerivAt φ (jac (V p)) (0,p))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ D, ‖φ (t,z) - z‖ < ε) :
    ∃ w : P → ℝ → ℂ,
      (∀ p : P, w p 0 = p ∧ AnalyticAt ℝ (w p) 0 ∧ HasDerivAt (w p) (-V p) 0 ∧
        ((fun t : ℝ => w p t - p.val + t • V p) =O[𝓝 0] fun t => t ^ 2)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (fun p : P => w p t) ∧
        {z | z ∈ D ∧ φ (t,z) ∈ P} = Set.range (fun p : P => w p t) := by
  let _ := hP.fintype
  have h := fun p : P => moving_point (hp p p.property) (h0 p p.property)
    (ha p p.property) (hd p p.property) hu
  choose w hw using h
  refine ⟨w, fun p => ⟨(hw p).1, (hw p).2.1, (hw p).2.2.1, (hw p).2.2.2.1⟩, ?_⟩
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : P, w p t ∈ D ∧ φ (t,w p t) = p ∧
      ∀ z ∈ D, φ (t,z) = p → w p t = z :=
    eventually_all.mpr fun p => (hw p).2.2.2.2
  filter_upwards [he] with t ht
  constructor
  · intro p q heq
    apply Subtype.ext
    exact (ht p).2.1.symm.trans ((congrArg (fun z => φ (t,z)) heq).trans (ht q).2.1)
  · ext z
    constructor
    · rintro ⟨hz, hφ⟩
      exact ⟨⟨φ (t,z), hφ⟩, (ht ⟨φ (t,z), hφ⟩).2.2 z hz rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(ht p).1, (ht p).2.1.symm ▸ p.property⟩


end Goldberg.Surgery
