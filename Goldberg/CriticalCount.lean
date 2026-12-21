import Goldberg.CriticalSplit
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Order

/-! An argument principle for analytic functions on concentric
discs with an annulus free of zeros, proved by dividing out linear factors. -/
namespace Goldberg.Critical
open Complex Metric Set
open scoped ENat
noncomputable section

variable {f g : ℂ → ℂ} {R T : ℝ}

/-- A finite set S may contain extra points. Each division removes one
unit of the total multiplicity and one unit of circle index. -/
theorem index_of_finite_zeros (hR : 0 < R) (hT : R < T)
    (S : Finset ℂ) (hS : ∀ z ∈ S, ‖z‖ < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 T))
    (hz : ∀ z ∈ ball (0 : ℂ) T, f z = 0 → z ∈ S) :
    HasIndex f R (∑ z ∈ S, analyticOrderNatAt f z) := by
  classical
  have hST : ∀ z ∈ S, z ∈ ball (0 : ℂ) T :=
    fun z h ↦ mem_ball_zero_iff.mpr ((hS z h).trans hT)
  have hfinite : ∀ (u : ℂ → ℂ), AnalyticOnNhd ℂ u (ball 0 T) →
      (∀ z ∈ ball (0 : ℂ) T, u z = 0 → z ∈ S) →
      ∀ z ∈ S, analyticOrderAt u z ≠ ⊤ := by
    intro u hu huv z hzs
    have hn : ‖(R : ℂ)‖ = R := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hrt : (R : ℂ) ∈ ball (0 : ℂ) T := mem_ball_zero_iff.mpr (hn.trans_lt hT)
    apply hu.analyticOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected
      hrt (hST z hzs)
    have hne : u (R : ℂ) ≠ 0 := fun h ↦ (hS _ (huv _ hrt h)).ne hn
    rw [(hu _ hrt).analyticOrderAt_eq_zero.mpr hne]
    simp
  generalize hn : ∑ z ∈ S, analyticOrderNatAt f z = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hno : ∀ z ∈ ball (0 : ℂ) T, f z ≠ 0
    · have he : n = 0 := by
        rw [← hn]
        apply Finset.sum_eq_zero
        intro z h
        rw [analyticOrderNatAt, (hf _ (hST z h)).analyticOrderAt_eq_zero.mpr
          (hno z (hST z h))]
        simp
      rw [he]
      exact hasIndex_zero_of_nonvanishing (hR.trans hT) hT hf.continuousOn hno
    push Not at hno
    obtain ⟨c, hc, hfc⟩ := hno
    have hcs := hz c hc hfc
    let v := dslope f c
    have hv : AnalyticOnNhd ℂ v (ball 0 T) := hf.dslope c
    have he : ∀ z : ℂ, (z-c) * v z = f z := fun z ↦ sub_smul_dslope_of_zero hfc z
    have hvz : ∀ z ∈ ball (0 : ℂ) T, v z = 0 → z ∈ S := by
      intro z hzt hzero
      apply hz z hzt
      rw [← he z, hzero, mul_zero]
    have hadd : ∀ z ∈ S, analyticOrderNatAt f z =
        (if z = c then 1 else 0) + analyticOrderNatAt v z := by
      intro z hzs
      have hh := analyticOrderAt_mul (f := fun w ↦ w - c) (by fun_prop)
        (hv z (hST z hzs))
      rw [show (fun w ↦ w-c) * v = f from funext he] at hh
      apply Nat.cast_injective (R := ℕ∞)
      rw [Nat.cast_add, Nat.cast_analyticOrderNatAt (hfinite f hf hz z hzs),
        Nat.cast_analyticOrderNatAt (hfinite v hv hvz z hzs), hh]
      by_cases h : z = c
      · subst z
        simp
      · simp [h, analyticOrderAt_id_sub_const_of_ne h]
    have hsum : n = 1 + ∑ z ∈ S, analyticOrderNatAt v z := by
      rw [← hn, Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
      simp [hcs]
    have hi := ih (∑ z ∈ S, analyticOrderNatAt v z) (by omega) (f := v) hv hvz rfl
    rw [hsum]
    exact ((hasIndex_sub (hS c hcs)).mul hi).congr fun z _ ↦ he z

/-- The annular nonvanishing hypothesis puts all zeros in a compact
subdisc. The finite zero set follows from analytic isolatedness. -/
theorem analytic_index (hR : 0 < R) (hT : R < T)
    (hf : AnalyticOnNhd ℂ f (ball 0 T))
    (ha : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ < T → f z ≠ 0) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ ‖z‖ < T ∧ f z = 0) ∧
      HasIndex f R (∑ z ∈ S, analyticOrderNatAt f z) := by
  classical
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 T := closedBall_subset_ball hT
  have hc := hf.mono hsub
  have hfin : {z : ℂ | ‖z‖ < T ∧ f z = 0}.Finite := by
    apply ((isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin
      hc.codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top).subset
    rintro z ⟨hzt, hz⟩
    have hzr : z ∈ closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr ((lt_of_not_ge fun h ↦ ha z h hzt hz).le)
    refine ⟨hzr, ?_⟩
    change ¬ (analyticOrderAt f z = 0 ∨ analyticOrderAt f z = ⊤)
    have hn : ‖(R : ℂ)‖ = R := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hrt := mem_closedBall_zero_iff.mpr hn.le
    refine not_or.mpr ⟨(hc z hzr).analyticOrderAt_ne_zero.mpr hz, ?_⟩
    apply hc.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected hrt hzr
    rw [(hc _ hrt).analyticOrderAt_eq_zero.mpr (ha _ hn.ge (hn.trans_lt hT))]
    simp
  have he : ∀ z, z ∈ hfin.toFinset ↔ ‖z‖ < T ∧ f z = 0 :=
    fun z ↦ hfin.mem_toFinset
  refine ⟨_, he, index_of_finite_zeros hR hT _ ?_ hf ?_⟩
  · intro z hz
    obtain ⟨ht, heq⟩ := (he z).mp hz
    exact lt_of_not_ge fun h ↦ ha z h ht heq
  · intro z hz hzero
    exact (he z).mpr ⟨mem_ball_zero_iff.mp hz, hzero⟩

/-- Argument principle for the derivative. All zeros of f' in
the open disk are counted with their analytic multiplicity. Marks of
f may repeat. The output n = 1 + total avoids natural subtraction. -/
theorem Factored.critical_count {n : ℕ} {a : Fin n → ℂ} {r M : ℝ}
    (hf : Factored f g a) (ha : ∀ i, ‖a i‖ ≤ r)
    (hr : 0 ≤ r) (hrT : r < T) (hT : T < 1) (hM : T * M < (n : ℝ) / 2)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 T))
    (hb : ∀ z : ℂ, ‖z‖ ≤ T → ‖deriv g z‖ < M) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ ‖z‖ < T ∧ deriv f z = 0) ∧
      n = 1 + ∑ z ∈ S, analyticOrderNatAt (deriv f) z := by
  obtain ⟨ρ, hrρ, hρT⟩ := exists_between hrT
  have hρ := hr.trans_lt hrρ
  have hi := hf.index (fun i ↦ (ha i).trans_lt hrρ) hρT.le hT hM hg hb
  have hd := (hf.analytic hT hg).deriv.mono ball_subset_closedBall
  have hn : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ < T → deriv f z ≠ 0 := by
    intro z hz hz'
    apply hf.annulus ha hT hM hg hb (hrρ.le.trans hz) hz'.le
    intro i he
    have hle := ha i
    rw [← he] at hle
    exact (hrρ.trans_le hz).not_ge hle
  obtain ⟨S, hS, hI⟩ := analytic_index hρ hρT hd hn
  exact ⟨S, hS, hi.unique ((hasIndex_id ρ).mul hI) hρ⟩

/-- An analytic function of index one with a zero at c has a simple
zero there and no other zeros. We keep the extra factor z explicitly
to avoid taking a quotient at the origin. -/
theorem simple_unique_of_index_two {c : ℂ} (hR : 0 < R) (hT : R < T)
    (hf : AnalyticOnNhd ℂ f (ball 0 T)) (hi : HasIndex (fun z ↦ z * f z) R 2)
    (ha : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ < T → f z ≠ 0)
    (hc : ‖c‖ < R) (hfc : f c = 0) :
    deriv f c ≠ 0 ∧ ∀ z : ℂ, ‖z‖ < T → f z = 0 → z = c := by
  let u := dslope f c
  have he : ∀ z : ℂ, (z-c) * u z = f z := fun z ↦ sub_smul_dslope_of_zero hfc z
  have hu : ∀ z : ℂ, ‖z‖ < T → u z ≠ 0 := by
    intro d hd hud
    have hdR : ‖d‖ < R := by
      apply lt_of_not_ge
      intro h
      apply ha d h hd
      rw [← he, hud, mul_zero]
    let v := dslope u d
    have hv : ∀ z : ℂ, (z-d) * v z = u z := fun z ↦ sub_smul_dslope_of_zero hud z
    have hvn : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ < T → v z ≠ 0 := by
      intro z hz hz' hvz
      apply ha z hz hz'
      rw [← he, ← hv, hvz, mul_zero, mul_zero]
    obtain ⟨S, _, hvI⟩ := analytic_index hR hT ((hf.dslope c).dslope d) hvn
    have heq := ((hasIndex_id R).mul ((hasIndex_sub hc).mul ((hasIndex_sub hdR).mul hvI))).congr
      (g := fun z ↦ z * f z) (fun z _ ↦ by rw [hv z, he z])
    have := hi.unique heq hR
    omega
  constructor
  · simpa [u, dslope_same] using hu c (hc.trans hT)
  · intro z hz hz'
    rw [← he z, mul_eq_zero] at hz'
    exact sub_eq_zero.mp (hz'.resolve_right (hu z hz))

/-- Critical-point count and simplicity for a split pair of zeros. -/
theorem split_critical {a b s : ℂ} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hr : r < 0.026)
    (hab : a ≠ b) (hg : AnalyticOnNhd ℂ g (closedBall 0 0.026))
    (hf : ∀ z : ℂ, ‖z‖ < 1 → f z = (z-a)*(z-b)*exp (g z))
    (hbound : ∀ z : ℂ, ‖z‖ ≤ 0.026 → ‖deriv g z‖ < 34) (hs : deriv f s ≠ 0) :
    ∃ c : ℂ, ‖c‖ < r ∧ deriv f c = 0 ∧ deriv (deriv f) c ≠ 0 ∧ c ≠ a ∧
      c ≠ b ∧ c ≠ s ∧ ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖ ∧
      ∀ z : ℂ, ‖z‖ < 0.026 → deriv f z = 0 → z = c := by
  obtain ⟨c, hc, hdc, ca, cb, cs, hineq⟩ :=
    split_exists ha hb hr hab hg hf hbound hs
  obtain ⟨R, hrR, hRT⟩ := exists_between hr
  let v : Fin 2 → ℂ := ![a,b]
  have hfact : Factored f g v := by
    intro z hz
    simpa [v, Fin.prod_univ_two] using hf z hz
  have hv : ∀ i, ‖v i‖ ≤ r := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have hT : (0.026 : ℝ) < 1 := by norm_num
  have hM : (0.026 : ℝ) * 34 < ((2 : ℕ) : ℝ) / 2 := by norm_num
  have hi := hfact.index (fun i ↦ (hv i).trans_lt hrR) hRT.le hT hM hg hbound
  have hfa := (hfact.analytic hT hg).deriv.mono ball_subset_closedBall
  have hR := ((norm_nonneg _).trans ha).trans_lt hrR
  have hann : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ < 0.026 → deriv f z ≠ 0 := by
    intro z hz hz'
    apply hfact.annulus hv hT hM hg hbound (hrR.le.trans hz) hz'.le
    intro i heq
    have hnear := hv i
    rw [← heq] at hnear
    exact (hrR.trans_le hz).not_ge hnear
  obtain ⟨hsimple, huniq⟩ := simple_unique_of_index_two hR hRT hfa hi hann (hc.trans hrR) hdc
  exact ⟨c, hc, hdc, hsimple, ca, cb, cs, hineq, huniq⟩

end
end Goldberg.Critical
