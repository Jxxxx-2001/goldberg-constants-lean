import Goldberg.Covering.CandidateFillCap

/-! Read the distances to the punctures from the order of the real image
of the cap. Neither of the two possible orientations is selected. -/
noncomputable section
namespace Goldberg.Barrier.NormalizedLens
open Set Complex
open scoped ComplexConjugate

variable {g : ℂ → ℂ} (hg : NormalizedLens lensMark g)
include hg

theorem cusp_image :
    ({g (-1),g 1} : Set ℂ) = {-((|(g 1).re| : ℝ):ℂ),((|(g 1).re| : ℝ):ℂ)} := by
  have he := hg.cap_ends
  have hi := (hg.cap_real (x := -1) (by norm_num)).1
  have hj := (hg.cap_real (x := 1) (by norm_num)).1
  simp only [cap_one,cap_neg_one] at he hi hj
  have e₁ : g (-1) = -((g 1).re:ℂ) := by apply Complex.ext <;> simp [he,hi]
  have e₂ : g 1 = ((g 1).re:ℂ) := by apply Complex.ext <;> simp [hj]
  rcases le_total 0 (g 1).re with h|h
  · rw [abs_of_nonneg h]
    exact congrArg₂ insert e₁ (congrArg (fun x : ℂ => ({x} : Set ℂ)) e₂)
  · rw [abs_of_nonpos h,ofReal_neg,neg_neg,pair_comm]
    exact congrArg₂ insert e₂ (congrArg (fun x : ℂ => ({x} : Set ℂ)) e₁)

theorem cap_range {y : ℝ} (hy : |y| ≤ |(g 1).re|) :
    ∃ t ∈ Icc (-1:ℝ) 1, (g (cap t)).re = y := by
  have he := hg.cap_ends
  have hl : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hr : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hy' := abs_le.mp hy
  rcases le_total 0 (g 1).re with h|h
  · rw [abs_of_nonneg h] at hy'
    exact isPreconnected_Icc.intermediate_value hl hr hg.cap_cont
      (by simpa only [he,cap_one,mem_Icc] using hy')
  · rw [abs_of_nonpos h,neg_neg] at hy'
    exact isPreconnected_Icc.intermediate_value hr hl hg.cap_cont
      (by simpa only [he,cap_one,mem_Icc] using hy')

theorem cap_inner_bound {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    |(g (cap x)).re| < |(g 1).re| := by
  let f : ℝ → ℝ := fun t => (g (cap t)).re
  have he : f (-1) = -f 1 := hg.cap_ends
  have hl : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hr : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hh : x ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hx
  have hu : f 1 = (g 1).re := by simp [f]
  rw [← hu]
  apply abs_lt.mpr
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (show (-1:ℝ) ≤ 1 by norm_num)
      hg.cap_cont hg.cap_inj with h|h
  · have h₁ : f (-1) < f x := h hl hh hx.1
    have h₂ : f x < f 1 := h hh hr hx.2
    rw [he] at h₁
    exact ⟨lt_of_le_of_lt (neg_le_neg (le_abs_self _)) h₁,h₂.trans_le (le_abs_self _)⟩
  · have h₁ : f x < f (-1) := h hl hh hx.1
    have h₂ : f 1 < f x := h hh hr hx.2
    rw [he] at h₁
    exact ⟨lt_of_le_of_lt (neg_abs_le _) h₂,h₁.trans_le (neg_le_abs _)⟩

theorem cap_inside {w : ℂ} (hw : w ∈ closure lens) (he : w ∉ ({-1,1} : Set ℂ))
    (hn : normSq w = 1) : (g w).im = 0 ∧ |(g w).re| < |(g 1).re| := by
  have hf : w ∈ frontier lens := by
    refine ⟨hw,fun h => ?_⟩
    exact (lens_iff.mp (interior_subset h)).2.1.ne hn
  have hx := (closure_lens_graph.mp hw).1
  have hw' := cap_of_frontier hf hn
  have hx' : w.re ∈ Ioo (-1:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro h
      rw [← h,cap_neg_one] at hw'
      exact he (Or.inl hw'.symm)
    · intro h
      rw [h,cap_one] at hw'
      exact he (Or.inr hw'.symm)
  simpa only [hw'] using And.intro (hg.cap_real hx).1 (hg.cap_inner_bound hx')

theorem cap_outside {w : ℂ} (hw : w ∈ closure lens) (hi : (g w).im = 0)
    (hn : normSq w ≠ 1) : |(g 1).re| < |(g w).re| := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := hg.cap_range h
  have heq : g (cap t) = g w := Complex.ext he ((hg.cap_real ht).1.trans hi.symm)
  have e := hg.closed.injOn (frontier_subset_closure (cap_mem ht)) hw heq
  exact hn (by rw [← e]; exact cap_norm ht)

end Goldberg.Barrier.NormalizedLens
