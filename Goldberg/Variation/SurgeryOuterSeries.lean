import Goldberg.Variation.SurgeryModel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Boundary convergence and holomorphy of the reflected outer extension. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

variable {a : ℕ → ℂ} {z c : ℂ} {ρ : ℝ}

private theorem series_dom (a : ℕ → ℂ) (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖a n * w^(n+1)‖ ≤ ‖a n‖ := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

theorem negativeSeries_cont (ha : Summable (fun n => ‖a n‖)) :
    ContinuousOn (negativeSeries a) (closedBall 0 1) := by
  apply continuousOn_tsum (f := fun n w => a n * w^(n+1)) (by intro n; fun_prop) ha
  intro n w hw
  exact series_dom a n w (by simpa [mem_closedBall] using hw)

theorem negativeSeries_holo (ha : Summable (fun n => ‖a n‖)) :
    DifferentiableOn ℂ (negativeSeries a) (ball 0 1) := by
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun n w => a n * w^(n+1)) ha
    (by intro n; fun_prop) isOpen_ball
  intro n w hw
  exact series_dom a n w (by simpa [mem_closedBall] using ball_subset_closedBall hw)

private theorem left_ne (hp : 0 < ρ) (hz : z ∈ closure (collar c ρ)) : z-c ≠ 0 :=
  norm_ne_zero_iff.mp (hp.trans_le (closure_collar hz).2).ne'

private theorem outside_first (hp : 0 < ρ) :
    MapsTo (fun w => (ρ:ℂ)/(w-c)) (collar c ρ) (ball 0 1) := by
  intro w hw
  have h := hw.2
  rw [mem_closedBall,dist_eq_norm,not_le] at h
  rw [mem_ball,dist_zero_right,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (div_lt_one (hp.trans h)).mpr h

private theorem outside_first_closure (hp : 0 < ρ) :
    MapsTo (fun w => (ρ:ℂ)/(w-c)) (closure (collar c ρ)) (closedBall 0 1) := by
  intro w hw
  have h := (closure_collar hw).2
  rw [mem_closedBall,dist_zero_right,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (div_le_one (hp.trans_le h)).mpr h

private theorem outside_second (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1) :
    MapsTo (reflectedRatio c ρ) (closure (collar c ρ)) (ball 0 1) := by
  intro w hw
  rw [mem_ball,dist_zero_right]
  exact ratio_inside hp hr (closure_collar hw).1

private theorem ratio_holo (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1) :
    DifferentiableOn ℂ (reflectedRatio c ρ) (closure (collar c ρ)) := by
  have he (w : ℂ) (hw : w ∈ closure (collar c ρ)) : 1-conj c*w ≠ 0 :=
    ratio_den_ne (by linarith) (closure_collar hw).1
  unfold reflectedRatio
  fun_prop (disch := exact he)

theorem reflect_conj_series (a : ℕ → ℂ) (w : ℂ) :
    conj (negativeSeries a (conj w)) = negativeSeries (fun n => conj (a n)) w := by
  simp only [negativeSeries,conj_tsum,map_mul,map_pow,conj_conj]

theorem outerSeries_regular (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (ha : Summable (fun n => ‖a n‖)) : DiffContOnCl ℂ (outerSeries c ρ a) (collar c ρ) := by
  have ha' : Summable (fun n => ‖conj (a n)‖) := by simpa using ha
  have hl : DifferentiableOn ℂ (fun w => (ρ:ℂ)/(w-c)) (closure (collar c ρ)) := by
    fun_prop (disch := exact fun _ hw => left_ne hp hw)
  have hr' := (negativeSeries_holo (a := fun n => conj (a n)) ha').comp
    (ratio_holo hp hr) (outside_second hp hr)
  have he : outerSeries c ρ a = fun w =>
      -negativeSeries a (ρ/(w-c)) + w^2 * negativeSeries (fun n => conj (a n))
        (reflectedRatio c ρ w) := by
    funext w
    rw [outerSeries,reflectedValue,reflect_conj_series]
  rw [he]
  have hs : DifferentiableOn ℂ (fun w => w^2 * negativeSeries (fun n => conj (a n))
      (reflectedRatio c ρ w)) (closure (collar c ρ)) :=
    (differentiableOn_id.pow 2).mul hr'
  exact ⟨((negativeSeries_holo ha).comp (hl.mono subset_closure)
      (outside_first hp)).neg.add (hs.mono subset_closure),
    ((negativeSeries_cont ha).comp hl.continuousOn (outside_first_closure hp)).neg.add
      hs.continuousOn⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {coeff : E → ℕ → ℂ} {O : ℂ → E →L[ℝ] ℂ}

theorem outside_regular (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (ha : ∀ x, Summable (fun n => ‖coeff x n‖))
    (he : ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ → ∀ x, O w x = outerSeries c ρ (coeff x) w)
    (x : E) : DiffContOnCl ℂ (fun w => O w x) (collar c ρ) := by
  have he' : EqOn (fun w => O w x) (outerSeries c ρ (coeff x)) (closure (collar c ρ)) :=
    fun w hw => he w (closure_collar hw).1 (closure_collar hw).2 x
  have h := outerSeries_regular hp hr (ha x)
  exact ⟨h.differentiableOn.congr (he'.mono subset_closure),h.continuousOn.congr he'⟩

theorem outside_readout (hp : 0 < ρ) (hr : ‖c‖ + ρ < 1)
    (ha : ∀ x, Summable (fun n => ‖coeff x n‖))
    (he : ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ → ∀ x, O w x = outerSeries c ρ (coeff x) w)
    (β : ℂ) (q : E) (x : ℝ × E) :
    DiffContOnCl ℂ (chartValue β q O x) (collar c ρ) := by
  have h := outside_regular hp hr ha he x.2
  have hd : Differentiable ℂ (fun w : ℂ =>
      (1-(1+M₀ β q^2)*x.1^2) • w + x.1 • fieldB β w) := by
    unfold fieldB
    simp only [Complex.real_smul]
    fun_prop
  have eq : chartValue β q O x = fun w =>
      ((1-(1+M₀ β q^2)*x.1^2) • w + x.1 • fieldB β w) + O w x.2 := by
    funext w; simp [chartValue,exterior,add_assoc]
  rw [eq]
  exact ⟨hd.differentiableOn.add h.differentiableOn, hd.continuous.continuousOn.add h.continuousOn⟩

end Goldberg.Surgery
