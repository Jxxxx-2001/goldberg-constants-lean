import Goldberg.Covering.BarrierRealPotential
import Goldberg.Covering.BarrierRealChart
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-! Construct the comparison solution directly by Schwarz reflection of
the logarithmic potential. The two excluded ends require no boundary values. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set Filter TauCeti
open scoped Topology ComplexConjugate

@[simp] theorem tau_conj (z : ℂ) : tau (conj z) = conj (tau z) := by
  simp only [tau,div_eq_mul_inv,map_mul,map_inv₀,show conj (2:ℂ) = 2 by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,conj_ofReal]]

theorem Q_conj : MapsTo (conj : ℂ → ℂ) Q Q := by
  intro z hz
  simpa only [Q,mem_ofPred_eq,tau_conj,conj_re] using hz

theorem walls_conj : MapsTo (conj : ℂ → ℂ) walls walls := by
  intro z hz
  simpa [walls] using hz

theorem Q_open : IsOpen Q := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have ht := (tau_analytic (Q_subset hz).1).continuousAt
  filter_upwards [continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hz.1),
    (continuous_re.continuousAt.comp ht).eventually (isOpen_Ioo.mem_nhds hz.2)] with w ha hb
  exact ⟨ha,hb⟩

private theorem walls_cases {z : ℂ} (hz : z ∈ walls) :
    z ∈ Q ∨ z.re = 0 ∨ z.re = 2 ∨ (tau z).re = 2 := by
  by_cases h₀ : z.re = 0
  · exact Or.inr (Or.inl h₀)
  by_cases h₂ : z.re = 2
  · exact Or.inr (Or.inr (Or.inl h₂))
  by_cases ht : (tau z).re = 2
  · exact Or.inr (Or.inr (Or.inr ht))
  have hr := lt_of_le_of_ne hz.2.1.1 (Ne.symm h₀)
  have htr : 0 < (tau z).re := by
    rw [tau,div_eq_mul_inv,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,re_ofReal_mul,inv_re]
    exact mul_pos (by norm_num) (div_pos hr (normSq_pos.mpr hz.1))
  exact Or.inl ⟨⟨hr,lt_of_le_of_ne hz.2.1.2 h₂⟩,⟨htr,lt_of_le_of_ne hz.2.2.2 ht⟩⟩

def foldUpper (z : ℂ) : ℂ := (z.re:ℂ) + (|z.im|:ℝ) * I

theorem foldUpper_pos {z : ℂ} (hz : 0 ≤ z.im) : foldUpper z = z := by
  rw [foldUpper,abs_of_nonneg hz,re_add_im]

theorem foldUpper_neg {z : ℂ} (hz : z.im < 0) : foldUpper z = conj z := by
  apply Complex.ext <;> simp [foldUpper,abs_of_neg hz]

theorem foldUpper_maps : MapsTo foldUpper walls closedUpperQ := by
  intro z hz
  rcases le_or_gt 0 z.im with h|h
  · rw [foldUpper_pos h]
    exact ⟨hz,h⟩
  · rw [foldUpper_neg h]
    exact ⟨walls_conj hz,show 0 ≤ (conj z).im by simp [h.le]⟩

theorem foldUpper_sides {z : ℂ} (hz : z.re = 2 ∨ (tau z).re = 2) :
    (foldUpper z).re = 2 ∨ (tau (foldUpper z)).re = 2 := by
  rcases le_or_gt 0 z.im with h|h
  · rwa [foldUpper_pos h]
  · simpa only [foldUpper_neg h,tau_conj,conj_re] using hz

def harmonicValue (μ : ℝ) (q : ℂ → ℂ) (z : ℂ) : ℝ :=
  (schwarzReflection (potential μ ∘ q) z).re

theorem harmonicValue_fold (μ : ℝ) (q : ℂ → ℂ) (z : ℂ) :
    harmonicValue μ q z = (potential μ (q (foldUpper z))).re := by
  unfold harmonicValue
  rcases le_or_gt 0 z.im with h|h
  · rw [schwarzReflection_of_im_nonneg h,foldUpper_pos h]
    rfl
  · rw [schwarzReflection_of_im_neg h,foldUpper_neg h,conj_re]
    rfl

variable {μ : ℝ} {q : ℂ → ℂ}

theorem MarkedChart.regular (h : MarkedChart μ q) (hp : 0 < μ) (hm : μ < 1) :
    ∀ z ∈ closedUpperQ, Regular μ (q z) := by
  intro z hz
  rcases walls_cases hz.1 with hq|ha|ho
  · exact regular_upper hp hm (h.upper z hq hz.2)
  · obtain ⟨hi,hr⟩ := h.axis z hz ha
    exact regular_real hp hm hi (hr.trans hm).le hr.ne
  · obtain ⟨hi,hr,hl⟩ := h.outer z hz ho
    exact regular_real hp hm hi hl hr.ne'

theorem MarkedChart.measure (h : MarkedChart μ q) (hp : 0 < μ) (hm : μ < 1) :
    MeasureData (harmonicValue μ q) := by
  let f := potential μ ∘ q
  have hc : ContinuousOn f closedUpperQ := fun z hz =>
    (h.regular hp hm z hz).analytic.continuousAt.comp_continuousWithinAt (h.continuous z hz)
  have hd : DifferentiableOn ℂ (schwarzReflection f) Q := by
    apply differentiableOn_schwarzReflection_of_symmetric Q_open Q_conj
    · exact hc.mono (fun _ hw => ⟨Q_subset hw.1,hw.2⟩)
    · intro z hz
      have hg := h.regular hp hm z ⟨Q_subset hz.1,le_of_lt (show 0 < z.im from hz.2)⟩
      exact (hg.analytic.comp (h.analytic z hz)).differentiableWithinAt
    · intro z hz hi
      have hg := h.regular hp hm z ⟨Q_subset hz,hi.ge⟩
      exact hg.real_arc (h.base z hz hi)
  have hb : ∀ z ∈ walls, harmonicValue μ q z ∈ Icc 0 1 := by
    intro z hz
    rw [harmonicValue_fold]
    exact (h.regular hp hm _ (foldUpper_maps hz)).bounds
  have ho : ∀ z ∈ walls, z.re = 2 ∨ (tau z).re = 2 → harmonicValue μ q z = 1 := by
    intro z hz he
    obtain ⟨hi,hr,hl⟩ := h.outer _ (foldUpper_maps hz) (foldUpper_sides he)
    rw [harmonicValue_fold]
    exact potential_outer hp hm hi hl hr
  refine ⟨?_,fun z hz => (hd.analyticAt (Q_open.mem_nhds hz)).harmonicAt_re,
    fun z hz => (hb z hz).1,(hb _ (Q_subset rootTwo_mem)).2,
    fun z hz hr => ho z hz (.inl hr),fun z hz hr => ho z hz (.inr hr)⟩
  have hfold : Continuous foldUpper := by unfold foldUpper; fun_prop
  exact (continuous_re.comp_continuousOn (hc.comp hfold.continuousOn foldUpper_maps)).congr
    (fun z _ => harmonicValue_fold μ q z)
end Goldberg.Barrier
