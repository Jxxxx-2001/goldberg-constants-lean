import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Open regions between two graphs. The strip parametrization collapses
each of its vertical end segments to a single point. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set

structure GraphPair (f g : ℝ → ℝ) : Prop where
  lo : Continuous f
  hi : Continuous g
  sep : ∀ x ∈ Ioo (-1 : ℝ) 1, f x < g x
  left : f (-1) = g (-1)
  right : f 1 = g 1

def region (f g : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (-1 : ℝ) 1 ∧ f z.re < z.im ∧ z.im < g z.re}

def point (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ) * I

@[simp] theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]
@[simp] theorem point_eta (z : ℂ) : point z.re z.im = z := re_add_im z

namespace GraphPair
private def chart (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  point p.1 (f p.1 + p.2 * (g p.1 - f p.1))

variable {f g : ℝ → ℝ} (h : GraphPair f g)
include h
theorem isOpen : IsOpen (region f g) := by
  exact (isOpen_Ioo.preimage continuous_re).inter
    ((isOpen_lt (h.lo.comp continuous_re) continuous_im).inter
      (isOpen_lt continuous_im (h.hi.comp continuous_re)))

private theorem cont : Continuous (chart f g) := by
  have hf := h.lo
  have hg := h.hi
  unfold chart point
  fun_prop

private theorem param :
    chart f g '' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = region f g := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    simp only [region,mem_ofPred_eq,chart,point_re,point_im]
    have hd := sub_pos.mpr (h.sep x hx)
    exact ⟨hx,lt_add_of_pos_right _ (mul_pos ht.1 hd),by
      linarith [mul_lt_mul_of_pos_right ht.2 hd]⟩
  intro hz
  obtain ⟨hx,hl,hr⟩ := hz
  have hd := sub_pos.mpr (h.sep z.re hx)
  refine ⟨(z.re,(z.im-f z.re)/(g z.re-f z.re)),⟨hx,div_pos (sub_pos.mpr hl) hd,
    (div_lt_one hd).mpr (sub_lt_sub_right hr _)⟩,?_⟩
  simp only [chart,div_mul_cancel₀ _ hd.ne',add_sub_cancel,point_eta]

theorem isConnected : IsConnected (region f g) := by
  rw [← h.param]
  exact ((isConnected_Ioo (by norm_num : (-1:ℝ)<1)).prod
    (isConnected_Ioo (by norm_num : (0:ℝ)<1))).image _ h.cont.continuousOn

private theorem closure_param :
    closure (region f g) = chart f g '' (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [← h.param]
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      ((isCompact_Icc.prod isCompact_Icc).image h.cont).isClosed
  have hs := image_closure_subset_closure_image
    (s := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) h.cont
  rwa [closure_prod_eq,closure_Ioo (by norm_num : (-1:ℝ) ≠ 1),
    closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hs

theorem isBounded : Bornology.IsBounded (region f g) := by
  apply Bornology.IsBounded.subset _ (subset_closure (s := region f g))
  rw [h.closure_param]
  exact ((isCompact_Icc.prod isCompact_Icc).image h.cont).isBounded

theorem alternatives {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (x ∈ Ioo (-1 : ℝ) 1 ∧ f x < g x) ∨ f x = g x := by
  rcases hx.1.eq_or_lt with e|hl
  · rw [← e]; exact .inr h.left
  rcases hx.2.eq_or_lt with e|hr
  · rw [e]; exact .inr h.right
  exact .inl ⟨⟨hl,hr⟩,h.sep x ⟨hl,hr⟩⟩

theorem frontier_iff {z : ℂ} : z ∈ frontier (region f g) ↔
    z.re ∈ Icc (-1 : ℝ) 1 ∧ (z.im = f z.re ∨ z.im = g z.re) := by
  rw [h.isOpen.frontier_eq,h.closure_param]
  constructor
  · rintro ⟨⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,hn⟩
    simp only [region,mem_ofPred_eq,chart,point_re,point_im] at *
    refine ⟨hx,?_⟩
    rcases h.alternatives hx with ⟨hi,hl⟩|he
    · rcases ht.1.eq_or_lt with he|hp
      · left; rw [← he]; ring
      rcases ht.2.eq_or_lt with he|hu
      · right; rw [he]; ring
      have hd := sub_pos.mpr hl
      exact (hn ⟨hi,lt_add_of_pos_right _ (mul_pos hp hd),by
        linarith [mul_lt_mul_of_pos_right hu hd]⟩).elim
    left; rw [he]; ring
  rintro ⟨hx,hy⟩
  refine ⟨?_,?_⟩
  · rcases hy with he|he
    · refine ⟨(z.re,0),⟨hx,left_mem_Icc.mpr zero_le_one⟩,?_⟩
      simp [chart,← he]
    · refine ⟨(z.re,1),⟨hx,right_mem_Icc.mpr zero_le_one⟩,?_⟩
      simp [chart,← he]
  intro hh
  exact hy.elim (ne_of_gt hh.2.1) (ne_of_lt hh.2.2)

end GraphPair
end Goldberg.Barrier
