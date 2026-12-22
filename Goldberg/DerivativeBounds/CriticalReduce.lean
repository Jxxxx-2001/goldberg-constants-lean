import Goldberg.DerivativeBounds.CriticalFactor
import Goldberg.DerivativeBounds.CriticalSplit

/-! The analytic bounds as explicit inputs. The
factorizations, derivative index and multiplicity comparisons are proved. -/
namespace Goldberg.Critical
open Complex Metric
noncomputable section

variable {f : ℂ → ℂ}

/-- A logarithmic derivative bound on the fixed test disk. -/
def LogBound (g : ℂ → ℂ) (M : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 0.026 → ‖deriv g z‖ < M

/-- The two rows of the three-zero estimates. Quantifying over the
logarithms avoids choosing a particular branch or ordering of marks. -/
def ThreeBounds (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∀ (a : Fin 3 → ℂ) (b : Fin n → ℂ) (g u : ℂ → ℂ),
    (∀ i, ‖a i‖ ≤ radius f) → (∀ i, ‖b i‖ ≤ radius f) →
    AnalyticOnNhd ℂ g disk → AnalyticOnNhd ℂ u disk →
    Factored f g a → Factored (swap f) u b →
    LogBound g (if n = 1 then 19 else 33) ∧ LogBound u (if n = 1 then 19 else 36)

/-- The single derivative estimate needed when the two zeros are distinct. -/
def SplitBound (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g disk →
    (∀ z : ℂ, ‖z‖ < 1 → f z = (z-a)*(z-b)*exp (g z)) → LogBound g 34

private theorem test_subset : closedBall (0 : ℂ) 0.026 ⊆ disk :=
  closedBall_subset_ball (by norm_num : (0.026 : ℝ) < 1)

theorem exclude_three_data {A B : Multiset ℂ}
    (h : Data f A B) (hm : A.card = 3) (hn : 0 < B.card) (hn' : B.card < 3)
    (hr : radius f ≤ 0.0255) (hb : ThreeBounds f B.card) : False := by
  have hfac := factor_data h
  rw [hm] at hfac
  obtain ⟨x,y,g,u,hx,hy,hg,hu,h0,h1⟩ := hfac
  obtain ⟨hbg,hbu⟩ := hb x y g u hx hy hg hu h0 h1
  have hR := hr.trans_lt (by norm_num : (0.0255 : ℝ) < 0.026)
  refine exclude_three h0 h1 (fun i ↦ (hx i).trans_lt hR)
    (fun i ↦ (hy i).trans_lt hR) ?_ (hg.mono test_subset) (hu.mono test_subset) hbg hbu
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with e | e <;> simp [e]

theorem split_data {a b s : ℂ} (h : Triple f a b s) (hab : a ≠ b)
    (hr : radius f ≤ 0.0255) (hb : SplitBound f a b) :
    ∃ c : ℂ, ‖c‖ < radius f ∧ deriv f c = 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ s ∧
      ‖2*c-a-b‖ < 34*‖(c-a)*(c-b)‖ := by
  obtain ⟨g,hg,h0⟩ := factor_triple h
  exact split_exists (le_radius (h.marked.mpr (by simp)))
    (le_radius (h.marked.mpr (by simp))) (hr.trans_lt (by norm_num)) hab
    (hg.mono test_subset) h0 (hb g hg h0) h.simple_one

end
end Goldberg.Critical
