import Goldberg.Variation.SurgeryOuterBuild

/-! Positive Laurent coefficients are scaled at the larger radius r while
negative coefficients are scaled at ρ. This gives an actual open overlap. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

def positiveSeries (a : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n : ℕ, a n * w ^ n

def innerSeries (c : ℂ) (ρ r : ℝ) (a b : ℕ → ℂ) (w : ℂ) : ℂ :=
  positiveSeries b ((w-c)/r) + reflectedValue c ρ a w

variable {a b : ℕ → ℂ} {u c : ℂ} {ρ r : ℝ}

private theorem positive_le (b : ℕ → ℂ) (n : ℕ) (hu : ‖u‖ ≤ 1) :
    ‖b n * u^n‖ ≤ ‖b n‖ := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

theorem positiveSeries_bound (hb : Summable fun n => ‖b n‖) (hu : ‖u‖ ≤ 1) :
    Summable (fun n => b n * u ^ n) ∧ ‖positiveSeries b u‖ ≤ ∑' n, ‖b n‖ := by
  have h (n : ℕ) := positive_le b n hu
  have h' := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hb
  exact ⟨Summable.of_norm_bounded hb h,(norm_tsum_le_tsum_norm h').trans (h'.tsum_le_tsum h hb)⟩

theorem positiveSeries_holo (hb : Summable fun n => ‖b n‖) :
    DifferentiableOn ℂ (positiveSeries b) (ball 0 1) := by
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => b n * z^n) hb
    (by intro n; fun_prop) isOpen_ball
  intro n w hw
  exact positive_le b n (by simpa [mem_closedBall] using ball_subset_closedBall hw)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℕ → E →L[ℝ] ℂ}

theorem exists_positive_eval
    (ha : ∀ x, Summable (fun n => ‖A n x‖)) (hb : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖)
    (hu : ‖u‖ ≤ 1) :
    ∃ L : E →L[ℝ] ℂ, ∀ x, L x = positiveSeries (fun n => A n x) u := by
  let l : E →ₗ[ℝ] ℂ :=
    { toFun := fun x => positiveSeries (fun n => A n x) u
      map_add' := by
        intro x y
        simp only [positiveSeries,map_add,add_mul]
        exact ((positiveSeries_bound (ha x) hu).1.tsum_add
          (positiveSeries_bound (ha y) hu).1)
      map_smul' := by
        intro r x
        simp only [positiveSeries,map_smul,Complex.real_smul,RingHom.id_apply,mul_assoc,
          tsum_mul_left] }
  have hl (x : E) : ‖l x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (positiveSeries_bound (ha x) hu).2.trans (hb x)
  exact ⟨l.mkContinuous 1 hl,fun _ => rfl⟩

private theorem inner_disk (hr : ‖c‖ + r < 1) (hu : u ∈ ball c r) : ‖u‖ ≤ 1 := by
  rw [mem_ball,dist_eq_norm] at hu
  linarith [norm_le_norm_sub_add u c]

private theorem inner_ratio (hr : 0 < r) :
    MapsTo (fun w => (w-c)/(r:ℂ)) (ball c r) (ball 0 1) := by
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  rw [mem_ball,dist_zero_right,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (div_lt_one hr).mpr hw

theorem innerSeries_holo (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    DifferentiableOn ℂ (innerSeries c ρ r a b) (ball c r) := by
  have ha' : Summable (fun n => ‖conj (a n)‖) := by simpa using ha
  have hd : DifferentiableOn ℂ (reflectedRatio c ρ) (ball c r) := by
    have he (w : ℂ) (hw : w ∈ ball c r) : 1-conj c*w ≠ 0 :=
      ratio_den_ne (by linarith) (inner_disk hr hw)
    unfold reflectedRatio
    fun_prop (disch := exact he)
  have hm : MapsTo (reflectedRatio c ρ) (ball c r) (ball 0 1) := by
    intro w hw
    rw [mem_ball,dist_zero_right]
    exact ratio_inside hp (by linarith) (inner_disk hr hw)
  have h := (negativeSeries_holo (a := fun n => conj (a n)) ha').comp hd hm
  have hs : DifferentiableOn ℂ (fun w : ℂ => (w-c)/(r:ℂ)) (ball c r) := by fun_prop
  have he : innerSeries c ρ r a b = fun w =>
      positiveSeries b ((w-c)/r) + w^2 * negativeSeries (fun n => conj (a n))
        (reflectedRatio c ρ w) := by
    funext w
    rw [innerSeries,reflectedValue,reflect_conj_series]
  rw [he]
  exact ((positiveSeries_holo hb).comp hs (inner_ratio (hp.trans hρ))).add
    ((differentiableOn_id.pow 2).mul h)

theorem exists_inside (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (ha : ∀ x, Summable (fun n => ‖A n x‖)) (ha' : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖)
    (hb : ∀ x, Summable (fun n => ‖B n x‖)) (hb' : ∀ x, (∑' n, ‖B n x‖) ≤ ‖x‖) :
    ∃ L : ℂ → E →L[ℝ] ℂ,
      (∀ w ∈ ball c r, ∀ x, L w x = innerSeries c ρ r (fun n => A n x) (fun n => B n x) w) ∧
      (∀ w ∈ ball c r, ∀ x : E, ‖L w x‖ ≤ 2 * ‖x‖) ∧
      (∀ x : E, DifferentiableOn ℂ (fun w => L w x) (ball c r)) := by
  have hi (w : ℂ) (hw : w ∈ ball c r) : ‖(w-c)/(r:ℂ)‖ ≤ 1 := by
    simpa [mem_closedBall] using ball_subset_closedBall (inner_ratio (hp.trans hρ) hw)
  have hj (w : ℂ) (hw : w ∈ ball c r) : ‖conj (reflectedRatio c ρ w)‖ ≤ 1 := by
    rw [norm_conj]
    exact (ratio_inside hp (by linarith) (inner_disk hr hw)).le
  have each (w : ℂ) : ∃ L : E →L[ℝ] ℂ, w ∈ ball c r →
      ∀ x, L x = innerSeries c ρ r (fun n => A n x) (fun n => B n x) w := by
    by_cases h : w ∈ ball c r
    · obtain ⟨L,hL⟩ := exists_positive_eval hb hb' (hi w h)
      obtain ⟨R,hR⟩ := exists_negative_eval ha ha' (hj w h)
      refine ⟨L + w^2 • (conjCLE.toContinuousLinearMap.comp R),?_⟩
      intro _ x
      change L x + w^2 * conj (R x) = _
      rw [hL,hR]
      rfl
    exact ⟨0,fun hw => (h hw).elim⟩
  choose L hL using each
  refine ⟨L,hL,?_,?_⟩
  · intro w hw x
    rw [hL w hw x,innerSeries,reflectedValue,two_mul]
    apply (norm_add_le _ _).trans
    refine add_le_add ((positiveSeries_bound (hb x) (hi w hw)).2.trans (hb' x)) ?_
    rw [norm_mul,norm_pow,norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (inner_disk hr hw))).trans
      ((negativeSeries_bound (ha x) (hj w hw)).2.trans (ha' x))
  intro x
  exact (innerSeries_holo hp hρ hr (ha x) (hb x)).congr (fun w hw => hL w hw x)

end Goldberg.Surgery
