import TauCeti.Analysis.Complex.Conformal.Moebius

/-! The disc automorphism fixing both imaginary boundary points that
moves a prescribed symmetric pair to the real diameter endpoints. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Metric TauCeti
open scoped ComplexConjugate

def stretch (t : ℝ) (z : ℂ) := (z - t * I) / (1 + t * I * z)

namespace stretch

variable {t : ℝ} (ht : |t| < 1)
include ht

theorem center : ‖(t:ℂ) * I‖ < 1 := by simpa [norm_mul] using ht

theorem denom {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : 1 + t * I * z ≠ 0 := by
  have hd := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) (center ht)
  simpa using hd

theorem cont : ContinuousOn (stretch t) (closedBall 0 1) := by
  have hn : Continuous (fun z : ℂ => z - t * I) := by fun_prop
  have hd : Continuous (fun z : ℂ => 1 + t * I * z) := by fun_prop
  exact hn.continuousOn.div hd.continuousOn (fun _ hz => denom ht hz)

theorem holo : DifferentiableOn ℂ (stretch t) (ball 0 1) := by
  unfold stretch
  simpa using differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (center ht)

theorem maps : MapsTo (stretch t) (ball 0 1) (ball 0 1) := by
  unfold stretch
  simpa using mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (center ht)

theorem maps_closed : MapsTo (stretch t) (closedBall 0 1) (closedBall 0 1) := by
  have hc : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← hc]
  exact (maps ht).closure_of_continuousOn (by rw [hc]; exact cont ht)

theorem inv {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : stretch (-t) (stretch t z) = z := by
  have hd := denom (t := -t) (by simpa using ht) (maps_closed ht hz)
  rw [stretch,div_eq_iff hd,ofReal_neg]
  have he : stretch t z * (1 + t * I * z) = z - t * I := div_mul_cancel₀ _ (denom ht hz)
  linear_combination he

theorem inv' {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : stretch t (stretch (-t) z) = z := by
  simpa only [neg_neg] using inv (t := -t) (by simpa using ht) hz

theorem closed : BijOn (stretch t) (closedBall 0 1) (closedBall 0 1) := by
  refine ⟨maps_closed ht,fun x hx y hy he => ?_,fun y hy => ?_⟩
  · rw [← inv ht hx,he,inv ht hy]
  · exact ⟨stretch (-t) y,maps_closed (t := -t) (by simpa using ht) hy,inv' ht hy⟩

theorem interior : BijOn (stretch t) (ball 0 1) (ball 0 1) := by
  refine ⟨maps ht,(closed ht).injOn.mono ball_subset_closedBall,fun y hy => ?_⟩
  exact ⟨stretch (-t) y,maps (t := -t) (by simpa using ht) hy,inv' ht (ball_subset_closedBall hy)⟩

theorem edge : BijOn (stretch t) (sphere 0 1) (sphere 0 1) := by
  rw [← closedBall_sdiff_ball]
  refine ⟨?_, (closed ht).injOn.mono sdiff_subset, ?_⟩
  · intro x hx
    refine ⟨maps_closed ht hx.1, fun hn => ?_⟩
    obtain ⟨y,hy,he⟩ := (interior ht).surjOn hn
    exact hx.2 ((closed ht).injOn (ball_subset_closedBall hy) hx.1 he ▸ hy)
  · intro y hy
    obtain ⟨x,hx,he⟩ := (closed ht).surjOn hy.1
    exact ⟨x,⟨hx,fun hn => hy.2 (he ▸ maps ht hn)⟩,he⟩

theorem fixed : stretch t I = I := by
  rw [stretch,div_eq_iff (denom ht (by simp : I ∈ closedBall (0:ℂ) 1))]
  linear_combination -t * I * Complex.I_sq

omit ht in
theorem symmetry (t : ℝ) (z : ℂ) : stretch t (-conj z) = -conj (stretch t z) := by
  simp [stretch,← neg_div]
  ring

omit ht in
private theorem move_positive {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) (hp : 0 < z.re) :
    ∃ t : ℝ, |t| < 1 ∧ stretch t z = 1 := by
  have hn : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
  have hs : z.re^2 + z.im^2 = 1 := by
    rw [sq,sq,← normSq_apply,normSq_eq_norm_sq,hn,one_pow]
  have hd : 0 < 1 + z.re := by linarith
  let t := z.im / (1 + z.re)
  have ht : |t| < 1 := by
    unfold t
    rw [abs_div,abs_of_pos hd,div_lt_one hd]
    exact lt_of_le_of_lt (abs_im_le_norm z) (by linarith)
  have he : t * (1 + z.re) = z.im := div_mul_cancel₀ _ hd.ne'
  have hf : t * z.im = 1 - z.re := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination z.im * he + hs
  refine ⟨t,ht,?_⟩
  rw [stretch,div_eq_iff (denom ht (sphere_subset_closedBall hz)),one_mul]
  apply Complex.ext <;> simp <;> linarith

omit ht in
theorem move {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) (hne : -conj z ≠ z) :
    ∃ t : ℝ, |t| < 1 ∧ (stretch t z = 1 ∨ stretch t z = -1) := by
  rcases lt_trichotomy 0 z.re with hp | hp | hp
  · obtain ⟨t,ht,he⟩ := move_positive hz hp
    exact ⟨t,ht,Or.inl he⟩
  · exact (hne (by apply Complex.ext <;> simp [← hp])).elim
  · obtain ⟨t,ht,he⟩ := move_positive (z := -conj z) (by simpa using hz) (by simpa)
    rw [symmetry] at he
    exact ⟨t,ht,Or.inr (by simpa using congrArg (fun w : ℂ => -conj w) he)⟩

end stretch
end Goldberg.Barrier
