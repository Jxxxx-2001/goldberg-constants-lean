import Goldberg.Variation.SurgeryOuterTrace

/-! Contractive scalar readout and the finitely supported modes of the
coordinate, tangential field and normalized forcing. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℕ → E →L[ℝ] ℂ} {c w : ℂ} {ρ r : ℝ}

theorem exists_laurent_eval (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (ha : ∀ x, Summable (fun n => ‖A n x‖)) (ha' : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖)
    (hb : ∀ x, Summable (fun n => ‖B n x‖)) (hb' : ∀ x, (∑' n, ‖B n x‖) ≤ ‖x‖) :
    ∃ e : ℂ → E →L[ℝ] ℂ, ∀ w ∈ overlap c ρ r, ∀ x, e w x =
      laurentValue c ρ r (fun n => A n x) (fun n => B n x) w := by
  obtain ⟨L,hL,_⟩ := exists_inside hp hρ hr ha ha' hb hb'
  obtain ⟨R,hR⟩ := exists_outside hp (by linarith : ‖c‖ + ρ < 1) ha ha'
  refine ⟨fun w => L w - R w,?_⟩
  intro w hw x
  obtain ⟨h₁,h₂⟩ := closure_collar (subset_closure hw.1)
  change L w x - R w x = _
  rw [hL w hw.2,hR w h₁ h₂,inner_sub_outer]

theorem laurentValue_bound {a b : ℕ → ℂ} (hp : 0 < ρ) (hρ : ρ < r)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (hw : w ∈ overlap c ρ r) :
    ‖laurentValue c ρ r a b w‖ ≤ (∑' n, ‖a n‖) + ∑' n, ‖b n‖ := by
  have h₁ : ρ ≤ ‖w-c‖ := (closure_collar (subset_closure hw.1)).2
  have h₂ : ‖w-c‖ < r := by simpa [mem_ball,dist_eq_norm] using hw.2
  have h₃ : ‖(ρ:ℂ)/(w-c)‖ ≤ 1 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_le_one (hp.trans_le h₁)).mpr h₁
  have h₄ : ‖(w-c)/(r:ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (hp.trans hρ)]
    exact (div_le_one (hp.trans hρ)).mpr h₂.le
  rw [laurentValue,add_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (negativeSeries_bound ha h₃).2 (positiveSeries_bound hb h₄).2)

theorem LaurentCoordinates.contractive (L : LaurentCoordinates E c ρ r)
    (hp : 0 < ρ) (hρ : ρ < r) (hw : w ∈ overlap c ρ r)
    (h : ∀ v, (∑' n, ‖L.neg n v‖) + (∑' n, ‖L.pos n v‖) ≤ ‖v‖) :
    ∀ v, ‖L.e w v‖ ≤ ‖v‖ := by
  intro v
  rw [L.read w hw]
  exact (laurentValue_bound hp hρ (L.neg_sum v) (L.pos_sum v) hw).trans (h v)

def quadraticMode (a b d : ℂ) (n : ℕ) :=
  if n = 0 then a else if n = 1 then b else if n = 2 then d else 0

theorem quadraticMode_eval (a b d w : ℂ) :
    positiveSeries (quadraticMode a b d) w = a + b*w + d*w^2 := by
  unfold positiveSeries
  rw [tsum_eq_sum (s := {0,1,2})]
  · simp [quadraticMode,add_assoc]
  intro n hn
  simp at hn
  simp [quadraticMode,hn.1,hn.2.1,hn.2.2]

theorem laurent_coord (hr : 0 < r) :
    laurentValue c ρ r 0 (quadraticMode c r 0) w = w := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [laurentValue,quadraticMode_eval]
  simp [negativeSeries,mul_div_cancel₀ _ hn]

theorem laurent_field (hr : 0 < r) (β : ℂ) :
    laurentValue c ρ r 0 (quadraticMode (fieldB β c)
      (-2*conj β*c*r) (-conj β*r^2)) w = fieldB β w := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [laurentValue,quadraticMode_eval,show negativeSeries 0 ((ρ:ℂ)/(w-c)) = 0 by
    simp [negativeSeries],add_zero,fieldB,fieldB]
  field_simp
  ring

theorem laurent_pole (hp : 0 < ρ) (a : ℂ) :
    laurentValue c ρ r (poleMode a ρ) 0 w = a/(w-c) := by
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [laurentValue,negativeSeries_pole,show positiveSeries 0 ((w-c)/(r:ℂ)) = 0 by
    simp [positiveSeries],zero_add,← mul_div_assoc,div_mul_cancel₀ _ hn]

end Goldberg.Surgery
