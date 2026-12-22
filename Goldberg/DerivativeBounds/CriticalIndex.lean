import Goldberg.DerivativeBounds.Critical
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.NormNum

/-! A version of the argument principle on circles. A nonzero
function on a circle has index n if it can be written as z^n times an
exponential of a continuous function there. Products add the indices. -/

namespace Goldberg.Critical

open Complex Filter Metric Set
open scoped Topology
noncomputable section

/-- Nonnegative index, recorded by an explicit continuous logarithm
after dividing by a monomial. -/
def HasIndex (f : ℂ → ℂ) (R : ℝ) (n : ℕ) : Prop :=
  ∃ h : ℂ → ℂ, ContinuousOn h (sphere 0 R) ∧
    ∀ z ∈ sphere (0 : ℂ) R, f z = z^n * exp (h z)

variable {f g : ℂ → ℂ} {R : ℝ} {m n : ℕ}

theorem HasIndex.mul (hf : HasIndex f R m) (hg : HasIndex g R n) :
    HasIndex (fun z ↦ f z * g z) R (m+n) := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨v, hv, hgv⟩ := hg
  refine ⟨fun z ↦ u z + v z, hu.add hv, fun z hz ↦ ?_⟩
  change f z * g z = z^(m+n) * exp (u z + v z)
  rw [hfu z hz, hgv z hz, pow_add, exp_add]
  ring

theorem HasIndex.congr (hf : HasIndex f R n)
    (he : ∀ z ∈ sphere (0 : ℂ) R, f z = g z) : HasIndex g R n := by
  obtain ⟨u, hu, hfu⟩ := hf
  exact ⟨u, hu, fun z hz ↦ (he z hz).symm.trans (hfu z hz)⟩

theorem hasIndex_exp (hg : ContinuousOn g (sphere 0 R)) :
    HasIndex (fun z ↦ exp (g z)) R 0 :=
  ⟨g, hg, fun z _ ↦ by simp⟩

theorem hasIndex_right (hf : ContinuousOn f (sphere 0 R))
    (hpos : ∀ z ∈ sphere (0 : ℂ) R, 0 < (f z).re) : HasIndex f R 0 := by
  refine (hasIndex_exp (hf.clog (fun z hz ↦ mem_slitPlane_iff.mpr (.inl (hpos z hz))))).congr ?_
  · intro z hz
    apply exp_log
    intro h
    simpa [h] using hpos z hz

theorem hasIndex_id (R : ℝ) : HasIndex (fun z ↦ z) R 1 :=
  ⟨fun _ ↦ 0, continuousOn_const, fun z _ ↦ by simp⟩

theorem hasIndex_sub {a : ℂ} (ha : ‖a‖ < R) :
    HasIndex (fun z ↦ z - a) R 1 := by
  have hn : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 0 := by
    rintro z hz rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hz
    exact (lt_irrefl 0) (((norm_nonneg _).trans_lt ha).trans_eq hz.symm)
  have h : HasIndex (fun z ↦ 1 - a / z) R 0 := by
    apply hasIndex_right (continuousOn_const.sub (continuousOn_const.div continuousOn_id hn))
    intro z hz
    change 0 < (1 - a / z).re
    rw [sub_re, one_re, sub_pos]
    apply (re_le_norm _).trans_lt
    rw [norm_div, mem_sphere_zero_iff_norm.mp hz]
    exact (div_lt_one ((norm_nonneg _).trans_lt ha)).mpr ha
  apply ((hasIndex_id R).mul h).congr
  intro z hz
  have hz0 := hn z hz
  rw [mul_sub, mul_one, ← mul_div_assoc]
  congr 1
  exact (div_eq_iff hz0).mpr (mul_comm _ _)

theorem hasIndex_prod {ι : Type*} {s : Finset ι} {a : ι → ℂ}
    (ha : ∀ i ∈ s, ‖a i‖ < R) :
    HasIndex (fun z ↦ ∏ i ∈ s, (z-a i)) R s.card := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.prod_empty, Finset.card_empty, exp_zero] using
      (hasIndex_exp (g := fun _ ↦ 0) (R := R) continuousOn_const)
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at ha
    simpa only [Finset.prod_cons, Finset.card_cons, Nat.add_comm] using
      (hasIndex_sub ha.1).mul (ih ha.2)

/-- Two lifts of the same circle-valued map differ by a constant. -/
private theorem exp_sub_const {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t, exp (u t) = exp (v t)) (t : ℝ) :
    u t - v t = u 0 - v 0 := by
  let S := exp ⁻¹' ({1} : Set ℂ)
  have : DiscreteTopology S :=
    (isCoveringMapOn_exp 1 (show (1 : ℂ) ∈ ({0} : Set ℂ)ᶜ from one_ne_zero)).discreteTopology_fiber
  have hd : ∀ t, u t - v t ∈ S := by
    intro t
    change exp (u t - v t) = 1
    rw [exp_sub, h t, div_self (exp_ne_zero _)]
  let w : ℝ → S := fun t ↦ ⟨u t - v t, hd t⟩
  have hw : Continuous w := (hu.sub hv).subtype_mk hd
  exact congrArg Subtype.val (((IsLocallyConstant.iff_continuous w).mpr hw).apply_eq_of_preconnectedSpace t 0)

/-- The continuous logarithm contributes no net change on going around
the circle. Thus a monomial exponent in such a decomposition is unique. -/
theorem HasIndex.unique (hf : HasIndex f R m) (hg : HasIndex f R n)
    (hR : 0 < R) : m = n := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨v, hv, hfv⟩ := hg
  let p := circleMap 0 R
  let L : ℝ → ℂ := fun t ↦ log R + t * I
  have hp : ∀ t, p t ∈ sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR.le
  have hL : ∀ t, exp (L t) = p t := by
    intro t
    simp only [L, p, circleMap_zero, exp_add, exp_log (ofReal_ne_zero.mpr hR.ne')]
  have hp' : Continuous p := continuous_circleMap _ _
  have hLc : Continuous L := by unfold L; fun_prop
  have hu' : Continuous (fun t ↦ (m : ℂ) * L t + u (p t)) :=
    (continuous_const.mul hLc).add (hu.comp_continuous hp' hp)
  have hv' : Continuous (fun t ↦ (n : ℂ) * L t + v (p t)) :=
    (continuous_const.mul hLc).add (hv.comp_continuous hp' hp)
  have he := exp_sub_const hu' hv' (fun t ↦ by
    rw [exp_add, exp_add, exp_nat_mul, exp_nat_mul, hL t, ← hfu _ (hp t), ← hfv _ (hp t)])
    (2 * Real.pi)
  have hp0 : p (2 * Real.pi) = p 0 := by
    simp [p, circleMap_zero, exp_two_pi_mul_I]
  rw [hp0] at he
  simp only [L, ofReal_zero, ofReal_mul, ofReal_ofNat] at he
  have hne : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hmn : (m : ℂ) = n := by
    apply mul_right_cancel₀ hne
    linear_combination he
  exact_mod_cast hmn

theorem hasIndex_zero_of_nonvanishing {T : ℝ} (hT : 0 < T) (hR : R < T)
    (hf : ContinuousOn f (ball 0 T)) (hn : ∀ z ∈ ball (0 : ℂ) T, f z ≠ 0) :
    HasIndex f R 0 := by
  have : ContractibleSpace (ball (0 : ℂ) T) :=
    (convex_ball (0 : ℂ) T).contractibleSpace ⟨0, mem_ball_self hT⟩
  have hs : IsSimplyConnected (ball (0 : ℂ) T) := by
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨v, hv, he⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_ball hf
    (by rintro ⟨x, hx, he⟩; exact hn x hx he)
  have sub : sphere (0 : ℂ) R ⊆ ball 0 T := by
    intro z hz
    exact mem_ball.mpr ((mem_sphere.mp hz).trans_lt hR)
  exact (hasIndex_exp (hv.mono sub)).congr fun _ hz ↦ he (sub hz)

theorem Factored.analytic {a : Fin n → ℂ} (hf : Factored f g a) (hR : R < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) :
    AnalyticOnNhd ℂ f (closedBall 0 R) := by
  intro z hz
  have hp : ∀ s : Finset (Fin n), AnalyticAt ℂ (fun w ↦ ∏ i ∈ s, (w - a i)) z := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | cons i s _ ih =>
      simp only [Finset.prod_cons]
      have hi : AnalyticAt ℂ (fun w ↦ w - a i) z := by fun_prop
      exact hi.mul ih
  have h := (hp Finset.univ).mul (hg z hz).cexp'
  exact h.congr (hf.eventuallyEq ((mem_closedBall_zero_iff.mp hz).trans_lt hR)).symm

/-- The index of z f' equals the number of zeros of f in its given
factorization. The hypothesis on M is the exact radius test. -/
theorem Factored.index {T M : ℝ} {a : Fin n → ℂ}
    (hf : Factored f g a) (ha : ∀ i, ‖a i‖ < R)
    (hRT : R ≤ T) (hT : T < 1) (hM : T*M < (n : ℝ)/2)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 T))
    (hb : ∀ z : ℂ, ‖z‖ ≤ T → ‖deriv g z‖ < M) :
    HasIndex (fun z ↦ z * deriv f z) R n := by
  have hsub : sphere (0 : ℂ) R ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_le hRT)
  have hzT : ∀ z ∈ sphere (0 : ℂ) R, ‖z‖ ≤ T :=
    fun z hz ↦ mem_closedBall_zero_iff.mp (hsub hz)
  have hne : ∀ z ∈ sphere (0 : ℂ) R, ∀ i, z ≠ a i := by
    intro z hz i heq
    rw [heq] at hz
    exact (ha i).ne (mem_sphere_zero_iff_norm.mp hz)
  have hfn : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0 := by
    intro z hz
    rw [hf z ((hzT z hz).trans_lt hT)]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne z hz i))
      (exp_ne_zero _)
  have hp := hasIndex_prod (s := Finset.univ) (a := a) (fun i _ ↦ ha i)
  rw [Finset.card_univ, Fintype.card_fin] at hp
  have hi : HasIndex f R n := (hp.mul (hasIndex_exp (hg.continuousOn.mono hsub))).congr
    (fun z hz ↦ (hf z ((hzT z hz).trans_lt hT)).symm)
  have hq : HasIndex (fun z ↦ z * logDeriv f z) R 0 := by
    have hfa := hf.analytic hT hg
    refine hasIndex_right ?_ ?_
    · exact continuousOn_id.mul
        ((hfa.deriv.continuousOn.mono hsub).div (hfa.continuousOn.mono hsub) hfn)
    intro z hz
    exact hf.radial_pos ((hzT z hz).trans_lt hT) (hg z (hsub hz)).differentiableAt
      (fun i ↦ (ha i).le.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm) (hne z hz)
      ((mul_le_mul (hzT z hz) (hb z (hzT z hz)).le (norm_nonneg _)
        ((norm_nonneg _).trans (hzT z hz))).trans_lt hM)
  refine (hi.mul hq).congr ?_
  intro z hz
  have hn := hfn z hz
  rw [logDeriv_apply]
  field_simp

/-- Opposite derivatives have the same index. In particular the two
rows with first multiplicity 3 have incompatible derivative data. -/
theorem equal_counts {f₁ f₂ : ℂ → ℂ}
    (hR : 0 < R) (h₁ : HasIndex (fun z ↦ z * deriv f₁ z) R m)
    (h₂ : HasIndex (fun z ↦ z * deriv f₂ z) R n)
    (hd : ∀ z ∈ sphere (0 : ℂ) R, deriv f₂ z = -deriv f₁ z) : m = n := by
  have he := hasIndex_exp (g := fun _ ↦ log (-1)) (R := R) continuousOn_const
  apply ((h₁.mul he).congr (g := fun z ↦ z * deriv f₂ z) ?_).unique h₂ hR
  intro z hz
  rw [exp_log (neg_ne_zero.mpr one_ne_zero), hd z hz]
  ring

/-- The two estimates for f and 1-f must correspond to the same count. -/
theorem Factored.count_eq {a : Fin m → ℂ} {b : Fin n → ℂ} {g' : ℂ → ℂ}
    {M N : ℝ} (hf : Factored f g a) (hf' : Factored (fun z ↦ 1 - f z) g' b)
    (ha : ∀ i, ‖a i‖ < R) (hb : ∀ i, ‖b i‖ < R)
    (hR : 0 < R) (hR' : R < 1) (hM : R*M < (m : ℝ)/2) (hN : R*N < (n : ℝ)/2)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hg' : AnalyticOnNhd ℂ g' (closedBall 0 R))
    (hbg : ∀ z : ℂ, ‖z‖ ≤ R → ‖deriv g z‖ < M)
    (hbg' : ∀ z : ℂ, ‖z‖ ≤ R → ‖deriv g' z‖ < N) : m = n :=
  equal_counts hR (hf.index ha le_rfl hR' hM hg hbg)
    (hf'.index hb le_rfl hR' hN hg' hbg') (fun _ _ ↦ deriv_const_sub 1)

/-- Eliminate both rows (3,1) and (3,2) of the table. -/
theorem exclude_three {a : Fin 3 → ℂ} {b : Fin n → ℂ} {g' : ℂ → ℂ}
    {M N : ℝ} (hf : Factored f g a) (hf' : Factored (fun z ↦ 1 - f z) g' b)
    (ha : ∀ i, ‖a i‖ < 0.026) (hb : ∀ i, ‖b i‖ < 0.026)
    (ht : (n = 1 ∧ M = 19 ∧ N = 19) ∨ (n = 2 ∧ M = 33 ∧ N = 36))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 0.026))
    (hg' : AnalyticOnNhd ℂ g' (closedBall 0 0.026))
    (hbg : ∀ z : ℂ, ‖z‖ ≤ 0.026 → ‖deriv g z‖ < M)
    (hbg' : ∀ z : ℂ, ‖z‖ ≤ 0.026 → ‖deriv g' z‖ < N) : False := by
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    have he := hf.count_eq hf' ha hb (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hg hg' hbg hbg'
    norm_num at he

end
end Goldberg.Critical
