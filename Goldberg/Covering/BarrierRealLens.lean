import Goldberg.Covering.BarrierRealJordan

/-! The right-hand polygon after compactification about √2. Its upper
edge is a semicircle. Its lower edge consists of two arcs and a segment. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set TauCeti

def lensBottom (x : ℝ) := Real.sqrt (1-x^2-4*(1-|x|)/(2+Real.sqrt 2))
def lensTop (x : ℝ) := Real.sqrt (1-x^2)
def lens := region lensBottom lensTop

theorem lens_pair : GraphPair lensBottom lensTop := by
  constructor
  · unfold lensBottom; fun_prop
  · unfold lensTop; fun_prop
  · intro x hx
    have ha : 0 < 1-|x| := sub_pos.mpr (abs_lt.mpr hx)
    have hb : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    apply (Real.sqrt_lt_sqrt_iff_of_pos hb).mpr
    exact sub_lt_self _ (by positivity)
  · norm_num [lensBottom,lensTop]
  · norm_num [lensBottom,lensTop]

theorem lens_jordan : IsJordanDomain lens := lens_pair.jordan

private theorem ns_left (z : ℂ) : normSq (1-z) = 1-2*z.re+normSq z := by
  simp only [normSq_apply,sub_re,sub_im,one_re,one_im]
  ring
private theorem ns_right (z : ℂ) : normSq (1+z) = 1+2*z.re+normSq z := by
  simp only [normSq_apply,add_re,add_im,one_re,one_im]
  ring
private theorem ns (z : ℂ) : normSq z = z.re^2+z.im^2 := by
  simp [normSq_apply,sq]

theorem lens_iff {z : ℂ} : z ∈ lens ↔
    0 < z.im ∧ normSq z < 1 ∧
    Real.sqrt 2 * (1-normSq z) < 2*normSq (1-z) ∧
    Real.sqrt 2 * (1-normSq z) < 2*normSq (1+z) := by
  have hd : 0 < 2 + Real.sqrt 2 := by positivity
  rw [ns_left,ns_right,ns]
  constructor
  · rintro ⟨_,hl,hr⟩
    have hi : 0 < z.im := lt_of_le_of_lt (Real.sqrt_nonneg _) hl
    unfold lensBottom at hl
    unfold lensTop at hr
    rw [Real.sqrt_lt' hi, sub_lt_comm, lt_div_iff₀ hd] at hl
    rw [Real.lt_sqrt hi.le] at hr
    exact ⟨hi,by linarith,by linarith [le_abs_self z.re],by linarith [neg_le_abs z.re]⟩
  rintro ⟨hi,hn,hl,hr⟩
  refine ⟨⟨by nlinarith,by nlinarith⟩,?_,Real.lt_sqrt_of_sq_lt (by linarith)⟩
  unfold lensBottom
  rw [Real.sqrt_lt' hi,sub_lt_comm,lt_div_iff₀ hd]
  rcases le_total 0 z.re with h|h
  · rw [abs_of_nonneg h]; linarith
  rw [abs_of_nonpos h]; linarith

theorem closure_lens_graph {z : ℂ} : z ∈ closure lens ↔
    z.re ∈ Icc (-1:ℝ) 1 ∧ lensBottom z.re ≤ z.im ∧ z.im ≤ lensTop z.re := by
  rw [show closure lens = frontier lens ∪ lens from
    by rw [lens_jordan.isOpen.frontier_eq,sdiff_union_of_subset subset_closure],mem_union,
    lens,lens_pair.frontier_iff]
  constructor
  · rintro (⟨hx,hy⟩|⟨hx,hl,hr⟩)
    · have hle : lensBottom z.re ≤ lensTop z.re := by
        rcases lens_pair.alternatives hx with h|h
        · exact h.2.le
        exact h.le
      rcases hy with h|h
      · rw [h]; exact ⟨hx,le_rfl,hle⟩
      rw [h]; exact ⟨hx,hle,le_rfl⟩
    exact ⟨Ioo_subset_Icc_self hx,hl.le,hr.le⟩
  rintro ⟨hx,hl,hr⟩
  rcases hl.eq_or_lt with e|hl
  · exact .inl ⟨hx,.inl e.symm⟩
  rcases hr.eq_or_lt with e|hr
  · exact .inl ⟨hx,.inr e⟩
  rcases lens_pair.alternatives hx with h|h
  · exact .inr ⟨h.1,hl,hr⟩
  exact ((hl.trans hr).ne h).elim

theorem closure_lens_iff {z : ℂ} : z ∈ closure lens ↔
    0 ≤ z.im ∧ normSq z ≤ 1 ∧
    Real.sqrt 2 * (1-normSq z) ≤ 2*normSq (1-z) ∧
    Real.sqrt 2 * (1-normSq z) ≤ 2*normSq (1+z) := by
  have hd : 0 < 2 + Real.sqrt 2 := by positivity
  rw [closure_lens_graph,ns_left,ns_right,ns]
  constructor
  · rintro ⟨hx,hl,hr⟩
    unfold lensBottom at hl
    unfold lensTop at hr
    rw [Real.sqrt_le_iff,sub_le_comm,le_div_iff₀ hd] at hl
    rw [Real.le_sqrt hl.1 (by nlinarith [hx.1,hx.2])] at hr
    exact ⟨hl.1,by linarith,by linarith [hl.2,le_abs_self z.re],
      by linarith [hl.2,neg_le_abs z.re]⟩
  rintro ⟨hi,hn,hl,hr⟩
  refine ⟨⟨by nlinarith,by nlinarith⟩,?_,Real.le_sqrt_of_sq_le (by linarith)⟩
  unfold lensBottom
  rw [Real.sqrt_le_iff,sub_le_comm,le_div_iff₀ hd]
  refine ⟨hi,?_⟩
  rcases le_total 0 z.re with h|h
  · rw [abs_of_nonneg h]; linarith
  rw [abs_of_nonpos h]; linarith
end Goldberg.Barrier
