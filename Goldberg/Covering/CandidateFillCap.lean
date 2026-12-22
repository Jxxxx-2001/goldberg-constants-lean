import Goldberg.Covering.CandidateFillBase

/-! The image of the top semicircle is a centered real interval. -/
noncomputable section
namespace Goldberg.Barrier.NormalizedLens
open Set Complex
open scoped ComplexConjugate

private theorem arc_inj {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (ha : ‖u‖ = 1) (hb : ‖v‖ = 1) (hr : u.re = v.re) : u = v := by
  have h₁ : u.re^2 + u.im^2 = 1 := by rw [sq,sq,← normSq_apply,normSq_eq_norm_sq,ha,one_pow]
  have h₂ : v.re^2 + v.im^2 = 1 := by rw [sq,sq,← normSq_apply,normSq_eq_norm_sq,hb,one_pow]
  rw [hr] at h₁
  exact Complex.ext hr (by nlinarith)

variable {g : ℂ → ℂ} (hg : NormalizedLens lensMark g)
include hg

theorem base_full {w : ℂ} (hw : w ∈ closure lens) (hn : ‖g w‖ = 1) :
    w.im = 0 ∧ |w.re| ≤ lensMark := by
  let f : ℝ → ℝ := fun x => (g x).re
  have hc : ContinuousOn f (Icc (-lensMark) lensMark) :=
    continuous_re.comp_continuousOn hg.base_cont
  have hpm := neg_le_self lensMark_pos.le
  have h₁ := left_mem_Icc.mpr hpm
  have h₂ := right_mem_Icc.mpr hpm
  have ht : (g w).re ∈ Icc (-1:ℝ) 1 := abs_le.mp ((abs_re_le_norm _).trans hn.le)
  have hi : (g w).re ∈ f '' Icc (-lensMark) lensMark := by
    rcases hg.ends with ⟨h,k⟩|⟨h,k⟩
    · exact isPreconnected_Icc.intermediate_value h₁ h₂ hc (by simpa only [f,h,k,neg_re,one_re] using ht)
    · exact isPreconnected_Icc.intermediate_value h₂ h₁ hc (by simpa only [f,h,k,neg_re,one_re] using ht)
  obtain ⟨x,hx,he⟩ := hi
  have hx' := abs_le.mpr hx
  have ha := frontier_subset_closure (lens_base hx')
  have heq : (x:ℂ) = w := hg.closed.injOn ha hw <|
    arc_inj (closed_bounds (hg.closed.mapsTo ha)).1 (closed_bounds (hg.closed.mapsTo hw)).1
      (hg.base_norm hx') hn he
  subst w
  exact ⟨rfl,hx'⟩

theorem outside_base {w : ℂ} (hw : w ∈ frontier lens)
    (hx : ¬(w.im = 0 ∧ |w.re| ≤ lensMark)) :
    (g w).im = 0 ∧ ‖g w‖ < 1 := by
  have he := hg.edge.mapsTo hw
  have hn := lt_of_le_of_ne (closed_bounds (frontier_subset_closure he)).2
    (fun e => hx (hg.base_full (frontier_subset_closure hw) e))
  exact ⟨(edge_dichotomy he).resolve_right hn.ne,hn⟩

theorem cap_real {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (g (cap x)).im = 0 ∧ ‖g (cap x)‖ < 1 := by
  apply hg.outside_base (cap_mem hx)
  rintro ⟨hi,hx'⟩
  have h := cap_norm hx
  rw [normSq_apply,hi,cap_re] at h
  rw [cap_re] at hx'
  nlinarith [sq_abs x,lensMark_lt,abs_nonneg x]

theorem cap_cont : ContinuousOn (fun t : ℝ => (g (cap t)).re) (Icc (-1:ℝ) 1) := by
  have h : Continuous cap := by
    have h := lens_pair.hi
    unfold cap point
    fun_prop
  exact continuous_re.comp_continuousOn (hg.cont.comp h.continuousOn fun _ hx =>
    frontier_subset_closure (cap_mem hx))

theorem cap_inj : InjOn (fun t : ℝ => (g (cap t)).re) (Icc (-1:ℝ) 1) := by
  intro x hx y hy he
  have heq : g (cap x) = g (cap y) :=
    Complex.ext he ((hg.cap_real hx).1.trans (hg.cap_real hy).1.symm)
  simpa using congrArg Complex.re (hg.edge.injOn (cap_mem hx) (cap_mem hy) heq)

theorem cap_ends : (g (cap (-1))).re = -(g (cap 1)).re := by
  have hp := hg.symm (cap 1) (frontier_subset_closure (cap_mem (by norm_num)))
  simp only [cap_one,map_one] at hp
  simp [hp]

theorem cap_pos : 0 < |(g 1).re| ∧ |(g 1).re| < 1 := by
  have hr := hg.cap_real (x := 1) (by norm_num)
  rw [cap_one] at hr
  refine ⟨abs_pos.mpr ?_,lt_of_le_of_lt (abs_re_le_norm _) hr.2⟩
  intro h
  have he := hg.cap_ends
  simp only [cap_one,h,neg_zero] at he
  have hh : (-1 : ℝ) = 1 := hg.cap_inj (by norm_num) (by norm_num) (by
    change (g (cap (-1))).re = (g (cap 1)).re
    rw [cap_one,h,he])
  norm_num at hh

end Goldberg.Barrier.NormalizedLens
