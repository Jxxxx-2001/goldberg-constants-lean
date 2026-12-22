import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Dirichlet lower bound in logarithmic coordinates. If h is harmonic
with 0 < h < D, the vector field F(D,v,h) grad h has divergence at most
|grad v|². Its flux vanishes where v = 0, and equals D times the flux of
h where v = D. The formula is C¹ across the seam v = h. -/
noncomputable section
namespace Goldberg.Star
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

private theorem positive_square (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · subst x
    rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) :=
      (show ContinuousAt (fun t : ℝ => max t 0) 0 by fun_prop).continuousWithinAt
    apply ht.congr'
    filter_upwards with t
    rw [slope_def_field]
    rcases le_or_gt t 0 with h|h
    · simp [max_eq_right h]
    · simp [max_eq_left h.le, sq, h.ne']
  · rw [max_eq_left hx.le]
    have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      apply ((hasDerivAt_id' x).pow 2).congr_deriv
      norm_num
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_left (le_of_lt hy)]

def F (D v h : ℝ) : ℝ :=
  2*v-h + max (h-v) 0 ^ 2/h - max (v-h) 0 ^ 2/(D-h)

def J (D v h p q : ℝ) : ℝ :=
  2*p-q + ((2*max (h-v) 0*(q-p))*h - max (h-v) 0 ^ 2*q)/h^2 -
    ((2*max (v-h) 0*(p-q))*(D-h) - max (v-h) 0 ^ 2*(-q))/(D-h)^2

theorem F_zero {D h : ℝ} (hh : 0 < h) : F D 0 h = 0 := by
  simp [F, max_eq_left hh.le, max_eq_right (neg_nonpos.mpr hh.le),sq,hh.ne']

theorem F_top {D h : ℝ} (hh : h < D) : F D D h = D := by
  unfold F
  rw [max_eq_left (sub_nonneg.mpr hh.le),max_eq_right (sub_nonpos.mpr hh.le)]
  have ht := sub_pos.mpr hh
  rw [sq (D-h),mul_div_cancel_right₀ _ ht.ne',zero_pow (by decide : 2 ≠ 0),zero_div]
  ring

theorem dF {v h : ℝ → ℝ} {x p q D : ℝ} (hv : HasDerivAt v p x)
    (hh : HasDerivAt h q x) (h₁ : 0 < h x) (h₂ : h x < D) :
    HasDerivAt (fun t => F D (v t) (h t)) (J D (v x) (h x) p q) x := by
  have hm := ((positive_square _).comp x (hh.sub hv)).div hh h₁.ne'
  have hp := ((positive_square _).comp x (hv.sub hh)).div (hh.const_sub D)
    (sub_pos.mpr h₂).ne'
  exact (((hv.const_mul 2).sub hh).add hm).sub hp

theorem square_bound {D h : ℝ} (v p q : ℝ) (hh : 0 < h) (ht : h < D) :
    J D v h p q * q ≤ p^2 := by
  unfold J
  rcases le_total v h with hle|hle
  · rw [max_eq_right (sub_nonpos.mpr hle),max_eq_left (sub_nonneg.mpr hle)]
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,zero_div]
    field_simp
    nlinarith only [sq_nonneg (p*h-v*q)]
  · rw [max_eq_left (sub_nonneg.mpr hle),max_eq_right (sub_nonpos.mpr hle)]
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,zero_div,add_zero]
    have := sub_pos.mpr ht
    field_simp
    nlinarith only [sq_nonneg (p*(D-h)-(D-v)*q)]

abbrev Rect (a b l r : ℝ) := Icc a b ×ˢ Icc l r

/-- Integrate a single coordinate derivative, retaining the transverse
boundary terms for cancellation between neighbouring cells. -/
private theorem axis {a b l r : ℝ} (hab : a ≤ b) (hlr : l ≤ r)
    (g : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (e : ℝ × ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (Rect a b l r)) (hp : Continuous p)
    (he : ContinuousOn e (Rect a b l r))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc l r, ∃ u, HasDerivAt (fun t => g t y) u x ∧
      u ≤ p y ^ 2 + e (x,y)) (dg : ℝ × ℝ → ℝ)
    (hD : ContinuousOn dg (Rect a b l r))
    (hdg : ∀ x ∈ Icc a b, ∀ y ∈ Icc l r, HasDerivAt (fun t => g t y) (dg (x,y)) x) :
    (∫ y in l..r, g b y) - (∫ y in l..r, g a y) ≤
      (b-a)*(∫ y in l..r, p y ^ 2) + ∫ z in Rect a b l r, e z ∂volume.prod volume := by
  have hc (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable (g x) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hlr (hg.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hx,h⟩))
  have hd' (y : ℝ) (hy : y ∈ Icc l r) :
      (∫ x in Icc a b, dg (x,y)) = g b y - g a y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hab]
      exact fun x hx => hdg x hx y hy
    · exact ContinuousOn.intervalIntegrable_of_Icc hab (hD.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩))
  have hi := hD.integrableOn_compact (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  have hi' : IntegrableOn (fun z : ℝ × ℝ => p z.2 ^ 2) (Rect a b l r) (volume.prod volume) :=
    (hp.comp continuous_snd |>.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hj := he.integrableOn_compact (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  have h₁ : (∫ y in l..r, g b y) - (∫ y in l..r, g a y) =
      ∫ z in Rect a b l r, dg z ∂volume.prod volume := by
    rw [← intervalIntegral.integral_sub (hc b (right_mem_Icc.mpr hab))
      (hc a (left_mem_Icc.mpr hab)), intervalIntegral.integral_of_le hlr,
      ← integral_Icc_eq_integral_Ioc, ← setIntegral_prod_swap, setIntegral_prod]
    · exact setIntegral_congr_fun measurableSet_Icc (fun y hy => (hd' y hy).symm)
    · exact (hD.comp (continuous_swap.continuousOn) (show MapsTo Prod.swap (Rect l r a b) (Rect a b l r) from fun _ h => ⟨h.2,h.1⟩)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  have h₂ : (∫ z in Rect a b l r, p z.2 ^ 2 ∂volume.prod volume) =
      (b-a)*(∫ y in l..r, p y ^ 2) := by
    rw [setIntegral_prod _ hi',integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
    dsimp only
    rw [intervalIntegral.integral_const,smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hlr]
  rw [h₁,← h₂,← integral_add hi' hj]
  apply setIntegral_mono_on hi (hi'.add hj) (measurableSet_Icc.prod measurableSet_Icc)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨u,hu,hle⟩ := hd x hx y hy
  exact (hdg x hx y hy).unique hu ▸ hle

abbrev Plane := ℝ → ℝ → ℝ
abbrev Reg (u : Plane) (s : Set (ℝ × ℝ)) := ContinuousOn (Function.uncurry u) s

variable {a b l r D : ℝ}

theorem Fc {v h : Plane} {S : Set (ℝ × ℝ)} (hv : Reg v S) (hh : Reg h S)
    (h₀ : ∀ z ∈ S, 0 < h z.1 z.2) (h₁ : ∀ z ∈ S, h z.1 z.2 < D) :
    Reg (fun x y => F D (v x y) (h x y)) S := by
  unfold Reg Function.uncurry at *
  unfold F
  exact (((continuousOn_const.mul hv).sub hh).add
    ((((hh.sub hv).sup continuousOn_const).pow 2).div hh (fun z hz => (h₀ z hz).ne'))).sub
    ((((hv.sub hh).sup continuousOn_const).pow 2).div (continuousOn_const.sub hh)
      (fun z hz => (sub_pos.mpr (h₁ z hz)).ne'))

theorem direction (hab : a ≤ b) (hlr : l ≤ r) (v h q k : Plane) (p : ℝ → ℝ)
    (hv : Reg v (Rect a b l r)) (hh : Reg h (Rect a b l r)) (hq : Reg q (Rect a b l r))
    (hk : Reg k (Rect a b l r)) (hp : Continuous p)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc l r,
      0 < h x y ∧ h x y < D ∧ HasDerivAt (fun t => v t y) (p y) x ∧
      HasDerivAt (fun t => h t y) (q x y) x ∧ HasDerivAt (fun t => q t y) (k x y) x) :
    (∫ y in l..r, F D (v b y) (h b y) * q b y) -
    (∫ y in l..r, F D (v a y) (h a y) * q a y) ≤
    (b-a)*(∫ y in l..r, p y ^ 2) +
      ∫ z in Rect a b l r, F D (v z.1 z.2) (h z.1 z.2) * k z.1 z.2 ∂volume.prod volume := by
  have h₀ (z : ℝ × ℝ) (hz : z ∈ Rect a b l r) := (hd z.1 hz.1 z.2 hz.2).1
  have h₁ (z : ℝ × ℝ) (hz : z ∈ Rect a b l r) := (hd z.1 hz.1 z.2 hz.2).2.1
  have hf := Fc hv hh h₀ h₁
  let dg (z : ℝ × ℝ) := J D (v z.1 z.2) (h z.1 z.2) (p z.2) (q z.1 z.2) * q z.1 z.2 +
    F D (v z.1 z.2) (h z.1 z.2) * k z.1 z.2
  have hdg (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc l r) :
      HasDerivAt (fun t => F D (v t y) (h t y)*q t y) (dg (x,y)) x := by
    obtain ⟨h₀',h₁',dv,dh,dq⟩ := hd x hx y hy
    exact (dF dv dh h₀' h₁').mul dq
  refine axis hab hlr (fun x y => F D (v x y) (h x y) * q x y) p _
    (hf.mul hq) hp (hf.mul hk) ?_ dg ?_ hdg
  · intro x hx y hy
    refine ⟨_, hdg x hx y hy, add_le_add ?_ le_rfl⟩
    exact square_bound _ _ _ (hd x hx y hy).1 (hd x hx y hy).2.1
  · refine ContinuousOn.add (ContinuousOn.mul ?_ hq) (hf.mul hk)
    unfold Reg Function.uncurry at hv hh hq
    have hp' : ContinuousOn (fun z : ℝ × ℝ => p z.2) (Rect a b l r) :=
      (hp.comp continuous_snd).continuousOn
    have nz (z : ℝ × ℝ) (hz : z ∈ Rect a b l r) := pow_ne_zero 2 (h₀ z hz).ne'
    have nz' (z : ℝ × ℝ) (hz : z ∈ Rect a b l r) := pow_ne_zero 2 (sub_pos.mpr (h₁ z hz)).ne'
    change ContinuousOn (fun z : ℝ × ℝ => J D (v z.1 z.2) (h z.1 z.2) (p z.2) (q z.1 z.2)) (Rect a b l r)
    unfold J
    have c (t : ℝ) : ContinuousOn (fun _ : ℝ × ℝ => t) (Rect a b l r) := continuousOn_const
    have m := (hh.sub hv).sup (c 0)
    have n := (hv.sub hh).sup (c 0)
    exact ((((c 2).mul hp').sub hq).add
      (((((c 2).mul m).mul (hq.sub hp')).mul hh |>.sub ((m.pow 2).mul hq)).div (hh.pow 2) nz)).sub
        (((((c 2).mul n).mul (hp'.sub hq)).mul ((c D).sub hh) |>.sub ((n.pow 2).mul hq.neg)).div
          (((c D).sub hh).pow 2) nz')

end Goldberg.Star
