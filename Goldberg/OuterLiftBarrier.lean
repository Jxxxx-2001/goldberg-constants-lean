import Goldberg.OuterLiftFloor

/-! Harmonic polynomial comparison on a normalized square. -/
noncomputable section
namespace Goldberg.Outer
open Set Metric
set_option maxHeartbeats 1000000

def box : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1}

theorem box_closed : IsClosed box :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)

theorem box_bounded : Bornology.IsBounded box := by
  apply (isBounded_closedBall (x := (0:ℂ)) (r := 2)).subset
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1,hz.2])

theorem box_edge {z : ℂ} (hz : z ∈ frontier box) : |z.re| = 1 ∨ |z.im| = 1 := by
  have hm := box_closed.frontier_subset hz
  by_contra! h
  have hh : IsOpen {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  exact hz.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hh.mem_nhds (show |z.re| < 1 ∧ |z.im| < 1 from
      ⟨hm.1.lt_of_ne h.1,hm.2.lt_of_ne h.2⟩)) (fun _ hx => ⟨hx.1.le,hx.2.le⟩)))

def barrier (z : ℂ) := z / 2 + (1 + z^2) / 4 + (1 - z^4) / 24

def middle (y : ℝ) := (1 - y^2) / 4 + (1 - y^4) / 24

theorem re_barrier (z : ℂ) :
    (barrier z).re = z.re / 2 + (1 + z.re^2 - z.im^2) / 4 +
      (1 - z.re^4 + 6*z.re^2*z.im^2 - z.im^4) / 24 := by
  unfold barrier
  apply mul_right_cancel₀ (by norm_num : (24:ℝ) ≠ 0)
  rw [← Complex.re_mul_ofReal]
  push_cast
  rw [show (z / 2 + (1 + z ^ 2) / 4 + (1 - z ^ 4) / 24) * 24 =
    z * 12 + (1 + z ^ 2) * 6 + (1 - z ^ 4) by ring]
  simp only [pow_succ, pow_zero,one_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.one_re,Complex.one_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem edge_bound {z : ℂ} (hz : z ∈ frontier box) :
    (barrier z).re ≤ max z.re 0 := by
  rw [re_barrier]
  have hm := box_closed.frontier_subset hz
  rcases box_edge hz with he|he
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with e|e <;> rw [e] <;>
      norm_num <;> linarith [sq_nonneg (z.im^2)]
  · have hx := abs_le.mp hm.1
    have hy : z.im ^ 2 = 1 := by rw [←sq_abs,he,one_pow]
    rw [show z.im ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, hy,one_pow],hy]
    rcases le_total z.re 0 with h|h
    · rw [max_eq_right h]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ z.re+1 by linarith),
        sq_nonneg (z.re^2)]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg h (sub_nonneg.mpr hx.2),sq_nonneg (z.re^2)]

theorem square_bound {W : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ z ∈ box, DifferentiableAt ℂ W z)
    (hm : ∀ z ∈ box, d * max z.re 0 ≤ (W z).re)
    {y : ℝ} (hy : |y| ≤ 1) :
    d * middle y ≤ (W (y * Complex.I)).re := by
  let G (z : ℂ) := Complex.exp (d * barrier z - W z)
  have hG : DifferentiableOn ℂ G (closure box) := by
    rw [box_closed.closure_eq]
    intro z hz
    have hb : DifferentiableAt ℂ barrier z := by unfold barrier; fun_prop
    exact (((hb.const_mul (d:ℂ)).sub (hw z hz)).cexp).differentiableWithinAt
  have he (z : ℂ) : ‖G z‖ ≤ 1 ↔ d * (barrier z).re ≤ (W z).re := by
    simp [G,Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re]
  have hf : ∀ z ∈ frontier box, ‖G z‖ ≤ 1 :=
    fun z hz => (he z).mpr ((mul_le_mul_of_nonneg_left (edge_bound hz) hd).trans
      (hm z (box_closed.frontier_subset hz)))
  have hm' : (y:ℂ)*Complex.I ∈ box := by simpa [box] using hy
  have h := (he _).mp (Complex.norm_le_of_forall_mem_frontier_norm_le box_bounded
    hG.diffContOnCl hf (subset_closure hm'))
  simpa [middle,re_barrier] using h

end Goldberg.Outer
