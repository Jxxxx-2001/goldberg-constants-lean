import Goldberg.DerivativeBounds.NodeCuspZero
import Mathlib.Tactic.LinearCombination

/-! Polynomial invariants of the two-dimensional S,T transformation law.
The invariants have weights four and six and vanish at infinity. Their
common zero set consists only of the origin. -/
noncomputable section
namespace Goldberg.Node
open UpperHalfPlane Filter
open scoped Topology

private theorem invariant_zero {x y : ℂ} (ha : x^2-x*y+y^2 = 0)
    (hb : (x+y)*(2*x-y)*(x-2*y) = 0) : x = 0 := by
  have h : 3*x^2 = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · linear_combination ha + h
    · linear_combination 4*ha - (x-2*y)*h
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

theorem cusp_defect {R Q : ℂ → ℂ}
    (hR : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ R z)
    (hQ : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ Q z)
    (hT : ∀ z : ℂ, 0 < z.im → R (z+1) = Q z ∧ Q (z+1) = R z)
    (hS : ∀ z : ℂ, 0 < z.im → R (-1/z) = z^2 * (R z - Q z) ∧ Q (-1/z) = -z^2 * Q z)
    (hR' : Tendsto (fun w : ℍ => R w) atImInfty (𝓝 0))
    (hQ' : Tendsto (fun w : ℍ => Q w) atImInfty (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → R z = 0 := by
  let A := fun z => R z ^ 2 - R z * Q z + Q z ^ 2
  let B := fun z => (R z + Q z) * (2*R z - Q z) * (R z - 2*Q z)
  have hA : ∀ z : ℂ, 0 < z.im → A z = 0 := by
    apply small_weight_zero (k := 4) (by decide)
    · intro z hz
      have hr := hR z hz
      have hq := hQ z hz
      unfold A
      fun_prop
    · intro z hz
      unfold A
      rw [(hT z hz).1,(hT z hz).2]
      ring
    · intro z hz
      unfold A
      rw [(hS z hz).1,(hS z hz).2]
      ring
    · simpa [A] using ((hR'.pow 2).sub (hR'.mul hQ')).add (hQ'.pow 2)
  have hB : ∀ z : ℂ, 0 < z.im → B z = 0 := by
    apply small_weight_zero (k := 6) (by decide)
    · intro z hz
      have hr := hR z hz
      have hq := hQ z hz
      unfold B
      fun_prop
    · intro z hz
      unfold B
      rw [(hT z hz).1,(hT z hz).2]
      ring
    · intro z hz
      unfold B
      rw [(hS z hz).1,(hS z hz).2]
      ring
    · simpa [B] using ((hR'.add hQ').mul ((hR'.const_mul 2).sub hQ')).mul
        (hR'.sub (hQ'.const_mul 2))
  exact fun z hz => invariant_zero (hA z hz) (hB z hz)

end Goldberg.Node
