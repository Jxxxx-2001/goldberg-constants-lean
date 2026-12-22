import Goldberg.Monodromy.TraceGeometry

/-! Summation over the sorted cuts. The tangent line to a² at π/7
allows repeated angles and fewer than seven slits. -/
noncomputable section
namespace Goldberg.Star
open Real Set Filter
open scoped Topology
variable {D L : ℝ} {P : ℝ → ℝ}

/-- Sum of squared half-widths, counting repeated directions as zero gaps. -/
def squares (a b : ℝ) : List ℝ → ℝ
  | [] => ((b-a)/2)^2
  | t :: ls => ((t-a)/2)^2 + squares t b ls

theorem cs (a b : ℝ) (ls : List ℝ) :
    π/7*(b-a) - ((ls.length:ℝ)+1)*(π/7)^2 ≤ squares a b ls := by
  induction ls generalizing a with
  | nil => simp only [List.length_nil,Nat.cast_zero,squares]; linarith [sq_nonneg ((b-a)/2-π/7)]
  | cons t ls ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,squares]
    linarith [ih t,sq_nonneg ((t-a)/2-π/7)]

theorem sum_gaps {a b : ℝ} {ls : List ℝ}
    (hs : (a :: ls).Pairwise (· ≤ ·))
    (he : ∀ t ∈ a :: ls, t ≤ b)
    (hg : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ ls, t ∉ Ioo x y) →
      P y - P x ≤ D*(y-x) - 3/8*((y-x)/2)^2) :
    P b - P a ≤ D*(b-a) - 3/8*squares a b ls := by
  induction ls generalizing a with
  | nil =>
    have hh := hg a b le_rfl (he a (by simp)) le_rfl (by simp)
    exact hh
  | cons t ls ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    have hat : a ≤ t := ha t (by simp)
    have h₁ := hg a t le_rfl hat (he t (by simp)) (by
      intro u hu h
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h.2.false
      exact h.2.not_ge ((List.pairwise_cons.mp ht).1 u hu))
    have h₂ := ih ht (fun u hu => he u (List.mem_cons_of_mem _ hu))
      (fun x y hx hxy hy hm => hg x y (hat.trans hx) hxy hy (by
        intro u hu h
        rcases List.mem_cons.mp hu with rfl|hu
        · exact h.1.not_ge hx
        exact hm u hu h))
    rw [squares]
    linarith only [h₁,h₂]

/-- Pass to the full cylinder before normalizing the trial potential.
L is the available logarithmic width of the target annulus. -/
theorem energy_limit {L e S : ℝ} (hL : 0 < L) (he : π < e)
    (hi : ∀ d : ℝ, π < d → d < e → d*(d/L*(2*π)) ≤ d*(2*π) - 3/8*S) :
    2*π/L ≤ 2*π/e - 3*S/(8*e^2) := by
    have ht : Filter.Tendsto (fun d : ℝ => d*(2*π) - 3/8*S - d*(d/L*(2*π)))
        (𝓝[<] e) (𝓝 (e*(2*π) - 3/8*S - e*(e/L*(2*π)))) :=
      (show ContinuousAt (fun d : ℝ => d*(2*π) - 3/8*S - d*(d/L*(2*π))) e by
        simp only [div_eq_mul_inv]; fun_prop).continuousWithinAt
    have h : 0 ≤ e*(2*π) - 3/8*S - e*(e/L*(2*π)) := by
      apply ge_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsLT he] with x hx
      exact sub_nonneg.mpr (hi x hx.1 hx.2)
    have he' := pi_pos.trans he
    field_simp at h ⊢
    linarith

theorem lower_length {a e : ℝ} {ls : List ℝ}
    (he : 0 < e) (hL : 0 < L) (hn : (a :: ls).length ≤ 7)
    (hen : 2*π/L ≤ 2*π/e - 3*squares a (a+2*π) ls/(8*e^2)) :
    e + 3*π/112 ≤ L := by
  rw [List.length_cons] at hn
  have hn' : (ls.length:ℝ)+1 ≤ 7 := by exact_mod_cast hn
  have hu : π^2/7 ≤ squares a (a+2*π) ls := by
    linarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (π/7)),cs a (a+2*π) ls]
  have h' : 2*π/L ≤ 2*π/e - 3*(π^2/7)/(8*e^2) := by
    exact hen.trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)) _)
  have hpi := pi_pos
  have hx : e^2 ≤ L * (e - 3*π/112) := by
    field_simp at h'
    linarith
  have hle : e ≤ L := by
    apply le_of_mul_le_mul_left _ he
    nlinarith [mul_pos hpi hL]
  apply le_of_mul_le_mul_left _ he
  nlinarith [mul_le_mul_of_nonneg_left hle hpi.le]

end Goldberg.Star
