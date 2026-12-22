import Goldberg.StarEnergy.StarField

/-! The four bilinear pieces of a tent on an angular gap. All energies
are computed before division by the square of the cylinder length. -/
noncomputable section
namespace Goldberg.Star
open Set MeasureTheory
set_option maxHeartbeats 300000
variable {W : ℂ → ℂ} {a b l r D : ℝ}

theorem sq_affine (u v l r : ℝ) :
    (∫ t in l..r, (u+v*t)^2) =
      (r-l)/3*((u+v*l)^2+(u+v*l)*(u+v*r)+(u+v*r)^2) := by
  let P (s : ℝ) := u^2*s+u*v*s^2+v^2*s^3/3
  have hd (s : ℝ) : HasDerivAt P ((u+v*s)^2) s := by
    apply ((((hasDerivAt_id' s).const_mul (u^2)).add
      (((hasDerivAt_id' s).pow 2).const_mul (u*v))).add
      ((((hasDerivAt_id' s).pow 3).const_mul (v^2)).div_const 3)).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P) (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold P
  ring

def cell (k c d e : ℝ) (x y : ℝ) := k*x + (c+d*x)*(e+y)

theorem cell_bound (hab : a ≤ b) (hlr : l ≤ r) (hw : Good D W a b l r)
    (k c d e : ℝ) :
    face D W l r b (cell k c d e b) - face D W l r a (cell k c d e a) +
    side D W a b r (fun x => cell k c d e x r) -
    side D W a b l (fun x => cell k c d e x l) ≤
    (b-a)*((r-l)/3*((k+d*e+d*l)^2+(k+d*e+d*l)*(k+d*e+d*r)+(k+d*e+d*r)^2)) +
    (r-l)*((b-a)/3*((c+d*a)^2+(c+d*a)*(c+d*b)+(c+d*b)^2)) := by
  rw [← sq_affine, ← sq_affine]
  refine rectangle hab hlr hw (cell k c d e) (fun t => k+d*e+d*t) (fun t => c+d*t) ?_ ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    unfold Function.uncurry cell
    fun_prop
  · fun_prop
  · fun_prop
  · intro x y
    apply (((hasDerivAt_id' x).const_mul k).add
      ((((hasDerivAt_id' x).const_mul d).const_add c).mul_const (e+y))).congr_deriv
    ring
  · intro x y
    apply ((((hasDerivAt_id' y).const_add e).const_mul (c+d*x)).const_add (k*x)).congr_deriv
    ring

theorem Good.sub {a' b' l' r' : ℝ} (hw : Good D W a b l r)
    (ha : a ≤ a') (hb : b' ≤ b) (hl : l ≤ l') (hr : r' ≤ r) :
    Good D W a' b' l' r' :=
  fun x hx y hy => hw x ⟨ha.trans hx.1,hx.2.trans hb⟩ y ⟨hl.trans hy.1,hy.2.trans hr⟩

theorem face_zero (hlr : l ≤ r) (hw : ∀ y ∈ Icc l r, Hol D W a y) :
    face D W l r a (fun _ => 0) = 0 := by
  unfold face
  refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
  intro y hy
  rw [uIcc_of_le hlr] at hy
  dsimp only
  rw [F_zero (show 0 < H W a y from (hw y hy).2.1),zero_mul]

theorem side_zero (hab : a ≤ b) (hw : ∀ x ∈ Icc a b, Hol D W x l) :
    side D W a b l (fun _ => 0) = 0 := by
  unfold side
  refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
  intro x hx
  rw [uIcc_of_le hab] at hx
  dsimp only
  rw [F_zero (show 0 < H W x l from (hw x hx).2.1),zero_mul]

private theorem join {m : ℝ} (ha : a ≤ m) (hb : m ≤ b)
    (v h q : ℝ → ℝ)
    (hc : ∀ u ∈ Icc a b, 0 < h u ∧ h u < D ∧
      ContinuousAt v u ∧ ContinuousAt h u ∧ ContinuousAt q u) :
    (∫ x in a..m, F D (v x) (h x)*q x) + (∫ x in m..b, F D (v x) (h x)*q x) =
    ∫ x in a..b, F D (v x) (h x)*q x := by
  have hcont : ContinuousOn (fun x => F D (v x) (h x)*q x) (Icc a b) := by
    intro x hx
    obtain ⟨h₀,h₁,hv,hh,hq⟩ := hc x hx
    apply ContinuousAt.continuousWithinAt
    unfold F
    have c (u : ℝ) : ContinuousAt (fun _ : ℝ => u) x := continuousAt_const
    exact (((((c 2).mul hv).sub hh).add
      ((((hh.sub hv).sup (c 0)).pow 2).div hh h₀.ne')).sub
      ((((hv.sub hh).sup (c 0)).pow 2).div ((c D).sub hh) (sub_pos.mpr h₁).ne')).mul hq
  exact intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc ha (hcont.mono (Icc_subset_Icc_right hb)))
    (ContinuousOn.intervalIntegrable_of_Icc hb (hcont.mono (Icc_subset_Icc_left ha)))

theorem face_add {m : ℝ} (hl : l ≤ m) (hr : m ≤ r)
    (hw : ∀ y ∈ Icc l r, Hol D W a y) :
    face D W l m a (fun _ => a) + face D W m r a (fun _ => a) =
    face D W l r a (fun _ => a) := by
  unfold face
  refine join hl hr (fun _ => a) (H W a) (X W a) ?_
  intro y hy
  obtain ⟨h,h₀,h₁⟩ := hw y hy
  exact ⟨h₀,h₁,continuousAt_const,(derivs h).2.2.1.continuousAt,
    (derivs h.deriv).2.2.1.continuousAt⟩

theorem side_add {m : ℝ} (ha : a ≤ m) (hb : m ≤ b)
    (hw : ∀ x ∈ Icc a b, Hol D W x l) :
    side D W a m l id + side D W m b l id = side D W a b l id := by
  unfold side
  refine join ha hb id (fun x => H W x l) (fun x => Y W x l) ?_
  intro x hx
  obtain ⟨h,h₀,h₁⟩ := hw x hx
  have hy : ContinuousAt (fun t => (deriv W (pt t l)).im) x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ (alongX h.deriv.differentiableAt)).continuousAt
  exact ⟨h₀,h₁,continuousAt_id,(derivs h).1.continuousAt,hy.neg⟩

theorem flat (hab : a ≤ b) (hlr : l ≤ r) (hw : Good D W a b l r) :
    face D W l r b (fun _ => b) - face D W l r a (fun _ => a) +
    side D W a b r id - side D W a b l id ≤ (b-a)*(r-l) := by
  have hv := cell_bound hab hlr hw 1 0 0 0
  rw [show cell 1 0 0 0 = (fun x _ => x) by funext x y; simp [cell]] at hv
  refine le_trans hv ?_
  exact le_of_eq (by ring)

end Goldberg.Star
