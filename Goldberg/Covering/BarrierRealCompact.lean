import Goldberg.Covering.BarrierRealTransform

/-! The compactification identifies both interiors. The closed polygon
excludes precisely the two prevertices corresponding to the cusps. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set

theorem uncompact_ne {z : ℂ} (hl : z ≠ -1) (hr : z ≠ 1) : uncompact z ≠ 0 := by
  have hn : 1+z ≠ 0 := by
    intro he
    apply hl
    linear_combination he
  exact mul_ne_zero rootTwo_ne (div_ne_zero hn (sub_ne_zero.mpr hr.symm))

theorem uncompact_closed_iff {z : ℂ} (hl : z ≠ -1) (hr : z ≠ 1) :
    uncompact z ∈ closedUpperQ ↔ z ∈ closure lens := by
  have h₁ := normSq_pos.mpr (sub_ne_zero.mpr hr.symm)
  have h₂ : 0 < normSq (1+z) := by
    apply normSq_pos.mpr
    intro he
    apply hl
    linear_combination he
  have hp : 0 < Real.sqrt 2 := by positivity
  have hp' : 0 < 2 * Real.sqrt 2 := by positivity
  rw [closure_lens_iff]
  simp only [closedUpperQ,mem_inter_iff,walls,mem_ofPred_eq,mem_Icc,
    tau_uncompact hl hr,uncompact_re,uncompact_im,sub_neg_eq_add,normSq_neg,
    le_div_iff₀ h₁,le_div_iff₀ h₂,div_le_iff₀ h₁,div_le_iff₀ h₂,zero_mul,
    mul_nonneg_iff_of_pos_left hp,mul_nonneg_iff_of_pos_left hp',sub_nonneg]
  have hn := uncompact_ne hl hr
  tauto

theorem uncompact_open_iff {z : ℂ} (hl : z ≠ -1) (hr : z ≠ 1) :
    uncompact z ∈ upperQ ↔ z ∈ lens := by
  have h₁ := normSq_pos.mpr (sub_ne_zero.mpr hr.symm)
  have h₂ : 0 < normSq (1+z) := by
    apply normSq_pos.mpr
    intro he
    apply hl
    linear_combination he
  have hp : 0 < Real.sqrt 2 := by positivity
  have hp' : 0 < 2 * Real.sqrt 2 := by positivity
  rw [lens_iff]
  simp only [upperQ,mem_inter_iff,Q,mem_ofPred_eq,mem_Ioo,
    tau_uncompact hl hr,uncompact_re,uncompact_im,sub_neg_eq_add,normSq_neg,
    div_pos_iff_of_pos_right h₁,div_pos_iff_of_pos_right h₂,div_lt_iff₀ h₁,div_lt_iff₀ h₂,
    mul_pos_iff_of_pos_left hp,mul_pos_iff_of_pos_left hp',sub_pos]
  tauto

theorem compactify_inj : InjOn compactify {z : ℂ | 0 ≤ z.re} := by
  intro z hz w hw he
  rw [← uncompact_compactify hz,← uncompact_compactify hw,he]

theorem compactify_closed : BijOn compactify closedUpperQ (closure lens \ {-1,1}) := by
  refine ⟨?_,compactify_inj.mono (fun _ hz => hz.1.2.1.1),?_⟩
  · intro z hz
    have hp := hz.1.2.1.1
    have hl := compactify_ne_neg_one hp hz.1.1
    have hr := compactify_ne_one hp
    refine ⟨(uncompact_closed_iff hl hr).mp ?_,by simp [hl,hr]⟩
    rwa [uncompact_compactify hp]
  intro z hz
  have hne : z ≠ -1 ∧ z ≠ 1 := by simpa using hz.2
  exact ⟨uncompact z,(uncompact_closed_iff hne.1 hne.2).mpr hz.1,compactify_uncompact hne.2⟩

theorem compactify_open : BijOn compactify upperQ lens := by
  refine ⟨?_,compactify_inj.mono (fun _ hz => hz.1.1.1.le),?_⟩
  · intro z hz
    have hp := hz.1.1.1.le
    have hl := compactify_ne_neg_one hp (Q_subset hz.1).1
    have hr := compactify_ne_one hp
    apply (uncompact_open_iff hl hr).mp
    rwa [uncompact_compactify hp]
  intro z hz
  have hi := (lens_iff.mp hz).1
  have hl : z ≠ -1 := by intro he; simp [he] at hi
  have hr : z ≠ 1 := by intro he; simp [he] at hi
  exact ⟨uncompact z,(uncompact_open_iff hl hr).mpr hz,compactify_uncompact hr⟩

end Goldberg.Barrier
