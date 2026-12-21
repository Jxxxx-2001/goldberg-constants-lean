import Goldberg.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Goldberg.Separation
import Goldberg.GeometryDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Moving all three marks, taking account of inactive marks and the common penalty. -/
noncomputable section
namespace Goldberg
open Set Filter Geometry
open scoped Topology ComplexConjugate

def Minimizes (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ (g : ℂ → ℂ) (x y u : ℂ), Triple g x y u → penalty f a b ≤ penalty g x y

/-- The precise two-sided motion needed from local surgery. -/
def Motions (a b s c : ℂ) : Prop :=
  ∀ d : ℂ × ℂ, ∃ A B S : ℝ → ℂ, A 0 = a ∧ B 0 = b ∧ S 0 = s ∧
    HasDerivAt A (-V a c d) 0 ∧ HasDerivAt B (-V b c d) 0 ∧
    HasDerivAt S (-V s c d) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ g : ℂ → ℂ, Triple g (A t) (B t) (S t)

theorem right_decrease {F : ℝ → ℝ} {q : ℝ} (hd : HasDerivAt F q 0) (hq : q < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F t < F 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hq),
    self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  simp only [zero_add,smul_eq_mul] at ht
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr h))) ht

private theorem active_scale {p v : ℂ} (hp : p ≠ 0) :
    (conj p * (-v)).re = - (v / p).re * ‖p‖ ^ 2 := by
  have hh : conj p * (-v) = -(v/p) * (p * conj p) := by
    rw [← mul_assoc, neg_mul, div_mul_cancel₀ _ hp]
    ring
  rw [hh, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]

private theorem below_barrier {p a b c : ℂ} {P : ℝ → ℂ} {r : ℝ} {d : ℂ × ℂ}
    {T : ℝ → ℝ}
    (hr : 0 < r) (hp : ‖p‖ ≤ r) (hP : P 0 = p)
    (hpd : HasDerivAt P (-V p c d) 0)
    (hT : T 0 = r)
    (htd : HasDerivAt T ((1/25 : ℝ) * dDeltaSq a b (-V a c d) (-V b c d)) 0)
    (hv : ‖p‖ = r → velocity a b p c r d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖P t‖ < T t := by
  rcases hp.eq_or_lt with he | hl
  · have hne : p ≠ 0 := norm_pos_iff.mp (by rwa [he])
    have hp' := norm_sq_curve hpd
    rw [hP,active_scale hne,he] at hp'
    have hder := hp'.sub (htd.pow 2)
    have hn : 2 * r ^ 2 * velocity a b p c r d < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (hv he)
    have hdiff : HasDerivAt (fun t => ‖P t‖ ^ 2 - T t ^ 2)
        (2 * r ^ 2 * velocity a b p c r d) (0 : ℝ) := by
      apply hder.congr_deriv
      rw [hT, velocity_apply]
      norm_num
      field_simp
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < T t :=
      (htd.continuousAt.eventually (lt_mem_nhds (show 0 < T 0 by rwa [hT]))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [right_decrease hdiff hn,hpos] with t ht ht0
    simp only [hP,he,hT,sub_self,sub_neg] at ht
    exact (sq_lt_sq₀ (norm_nonneg _) ht0.le).mp ht
  · have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ‖P t‖ < T t :=
      hpd.continuousAt.norm.eventually_lt htd.continuousAt (by rwa [hP,hT])
    exact ht.filter_mono nhdsWithin_le_nhds

/-- A minimizing split configuration cannot have a simultaneously decreasing direction. -/
theorem no_descent {f : ℂ → ℂ} {a b s c : ℂ}
    (h : Triple f a b s) (hm : Minimizes f a b)
    (hr : radius f ≤ 0.0255) (hmotion : Motions a b s c) :
    ¬ ∃ d : ℂ × ℂ, (‖a‖ = radius f → velocity a b a c (radius f) d < 0) ∧
       (‖b‖ = radius f → velocity a b b c (radius f) d < 0) ∧
       (‖s‖ = radius f → velocity a b s c (radius f) d < 0) := by
  rintro ⟨d,ha,hb,hs⟩
  obtain ⟨A,B,S,hA,hB,hS,da,db,ds,hnear⟩ := hmotion d
  have h1 : ‖a‖ ≤ radius f := le_radius (h.marked.mpr (by simp))
  have h2 : ‖b‖ ≤ radius f := le_radius (h.marked.mpr (by simp))
  have h3 : ‖s‖ ≤ radius f := le_radius (h.marked.mpr (by simp))
  let T (t : ℝ) := radius f + (1/25 : ℝ) * (delta (A t) (B t) ^ 2 - delta a b ^ 2)
  have hT : T 0 = radius f := by simp [T,hA,hB]
  have hd : HasDerivAt (fun u => delta (A u) (B u) ^ 2)
      (dDeltaSq a b (-V a c d) (-V b c d)) 0 := by
    simpa only [delta,norm_div] using
      (delta_sq_velocity (c := c) (d := d) hr h1 h2 hA hB da db)
  have dT : HasDerivAt T ((1/25 : ℝ) * dDeltaSq a b (-V a c d) (-V b c d)) 0 :=
    ((hd.sub_const (delta a b ^ 2)).const_mul (1/25 : ℝ)).const_add (radius f)
  have haa := below_barrier (a := a) (b := b) (c := c) (d := d) h.radius_pos h1 hA da hT dT ha
  have hbb := below_barrier (a := a) (b := b) (c := c) (d := d) h.radius_pos h2 hB db hT dT hb
  have hss := below_barrier (a := a) (b := b) (c := c) (d := d) h.radius_pos h3 hS ds hT dT hs
  obtain ⟨t,⟨g,hg⟩,hAt,hBt,hSt⟩ := (hnear.and (haa.and (hbb.and hss))).exists
  have hh : radius g < T t := by
    rw [hg.radius_eq]
    exact max_lt (max_lt hAt hBt) hSt
  have hlow := hm g _ _ _ hg
  unfold penalty at hlow
  dsimp only [T] at hh
  linarith

theorem split_impossible {f : ℂ → ℂ} {a b s c : ℂ}
    (h : Triple f a b s) (hm : Minimizes f a b)
    (hr : radius f ≤ 0.0255) (hc : ‖c‖ < radius f)
    (hcrit : ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖) (hmotion : Motions a b s c) : False := by
  obtain ⟨u,v,w,hu,hv,hw,hsum,ha,hb,hs,hvel⟩ :=
    weights_three _ _ _ _ _ _ (no_descent h hm hr hmotion)
  exact impossible_velocity hr hc (le_radius (h.marked.mpr (by simp : a = a ∨ a = b ∨ a = s)))
    (le_radius (h.marked.mpr (by simp : b = a ∨ b = b ∨ b = s))) hu hv hw hsum ha hb hs hcrit hvel
end Goldberg
