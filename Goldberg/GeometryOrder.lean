import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

/-!
# Multiplicities on a moving branch

Only local agreement with the outer coordinate chart is required.
The composition formula for analytic orders also treats infinite order.
-/

open Filter Topology

namespace Goldberg.Geometry

variable {f g φ : ℂ → ℂ} {p q : ℂ}

/-- A regular change of the independent variable preserves marked multiplicity. -/
theorem order_comp (v : ℂ) (he : φ p = q) (hφ : AnalyticAt ℂ φ p)
    (hd : deriv φ p ≠ 0) :
    analyticOrderNatAt (fun z => f (φ z) - v) p =
      analyticOrderNatAt (fun z => f z - v) q := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => f z - v) hφ hd
  rw [he] at h
  unfold analyticOrderNatAt
  exact congrArg ENat.toNat h

/-- The formula remains true after gluing a different function away from p. -/
theorem order_local_comp (v : ℂ) (he : φ p = q) (hφ : AnalyticAt ℂ φ p)
    (hd : deriv φ p ≠ 0) (hg : g =ᶠ[𝓝 p] f ∘ φ) :
    analyticOrderNatAt (fun z => g z - v) p =
      analyticOrderNatAt (fun z => f z - v) q := by
  have hloc : (fun z => g z - v) =ᶠ[𝓝 p] (fun z => f (φ z) - v) := by
    filter_upwards [hg] with z hz
    exact congrArg (fun y => y - v) hz
  refine Eq.trans ?_ (order_comp (f := f) v he hφ hd)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hloc]

/-- The moving coordinate change preserves all marked multiplicities at
the same times. The parameter filter may be one-sided or two-sided. -/
theorem order_moving {T ι : Type*} {l : Filter T}
    {G Φ : T → ℂ → ℂ} {w : T → ι → ℂ} {P : ι → ℂ}
    (he : ∀ᶠ t in l, ∀ i, Φ t (w t i) = P i)
    (hφ : ∀ᶠ t in l, ∀ i, AnalyticAt ℂ (Φ t) (w t i))
    (hd : ∀ᶠ t in l, ∀ i, deriv (Φ t) (w t i) ≠ 0)
    (hg : ∀ᶠ t in l, ∀ i, G t =ᶠ[𝓝 (w t i)] f ∘ Φ t) :
    ∀ᶠ t in l, ∀ i v, analyticOrderNatAt (fun z => G t z - v) (w t i) =
      analyticOrderNatAt (fun z => f z - v) (P i) := by
  filter_upwards [he, hφ, hd, hg] with t ht ha hn hl
  intro i v
  exact order_local_comp v (ht i) (ha i) (hn i) (hl i)

/-- Transport the precise fibre over each target. The indexing set may be the
subtype of original marks. The outer chart need only agree with g locally.
The exclusion hypothesis rules out extra roots away from those branches. -/
theorem marked_fibres {ι : Type*} {D T : Set ℂ} {w P : ι → ℂ}
    (hw : ∀ i, w i ∈ D)
    (hex : ∀ z ∈ D, g z ∈ T → z ∈ Set.range w)
    (he : ∀ i, φ (w i) = P i)
    (hφ : ∀ i, AnalyticAt ℂ φ (w i))
    (hd : ∀ i, deriv φ (w i) ≠ 0)
    (hg : ∀ i, g =ᶠ[𝓝 (w i)] f ∘ φ) :
    (∀ v ∈ T, {z | z ∈ D ∧ g z = v} = w '' {i | f (P i) = v}) ∧
    (∀ i v, analyticOrderNatAt (fun z => g z - v) (w i) =
      analyticOrderNatAt (fun z => f z - v) (P i)) := by
  have hval (i : ι) : g (w i) = f (P i) := by
    exact (hg i).eq_of_nhds.trans (congrArg f (he i))
  constructor
  · intro v hv
    ext z
    constructor
    · rintro ⟨hz, hzv⟩
      obtain ⟨i, rfl⟩ := hex z hz (hzv.symm ▸ hv)
      exact ⟨i, (hval i).symm.trans hzv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hw i, (hval i).trans hi⟩
  · intro i v
    exact order_local_comp v (he i) (hφ i) (hd i) (hg i)

end Goldberg.Geometry
