import Goldberg.Covering.CandidateFillHalf
import Goldberg.Covering.CandidateFillMark
import Goldberg.Covering.BarrierRealCompact
import Goldberg.Covering.BarrierRealDisk

/-! Removing the real base and the two cusps leaves exactly the closed
right half-cell in ℍ and the two-punctured closed upper half of the
open unit disc. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set UpperHalfPlane

theorem closure_upperDisk_iff {w : ℂ} : w ∈ closure upperDisk ↔ 0 ≤ w.im ∧ ‖w‖ ≤ 1 := by
  constructor
  · have hs : upperDisk ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ 1} := by
      intro z hz
      refine ⟨hz.1.le,?_⟩
      have hn := hz.2
      rw [normSq_eq_norm_sq] at hn
      nlinarith
    exact fun hw => closure_minimal hs ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)) hw
  rintro ⟨hi,hn⟩
  have hs : w.re^2 + w.im^2 = ‖w‖^2 := by rw [sq,sq,← normSq_apply,normSq_eq_norm_sq]
  have hx : w.re ∈ Icc (-1:ℝ) 1 := abs_le.mp ((abs_re_le_norm w).trans hn)
  rcases hi.eq_or_lt with he | hp
  · apply frontier_subset_closure
    rw [upperDisk_graph,upperDisk_pair.frontier_iff]
    exact ⟨hx,Or.inl he.symm⟩
  rcases hn.eq_or_lt with he | hl
  · apply frontier_subset_closure
    rw [upperDisk_graph,upperDisk_pair.frontier_iff]
    refine ⟨hx,Or.inr ?_⟩
    unfold lensTop
    rw [show 1 - w.re^2 = w.im^2 by nlinarith,Real.sqrt_sq hi]
  exact subset_closure (show w ∈ upperDisk from ⟨hp,by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]⟩)

theorem right_of_closed {z : ℂ} (hz : z ∈ closedUpperQ) (hi : 0 < z.im) :
    z ∈ ((↑) : ℍ → ℂ) '' {w : ℍ | w ∈ Candidate.region ∧ 0 ≤ w.re} := by
  let w : ℍ := ⟨z,hi⟩
  have hr : 0 ≤ w.re := hz.1.2.1.1
  refine ⟨w,⟨?_,hr⟩,rfl⟩
  rw [Candidate.mem_region,abs_of_nonneg hr]
  refine ⟨hz.1.2.1.2,?_⟩
  have hτ : (tau w).re ≤ 2 := hz.1.2.2.2
  rw [Candidate.RightChart.tau_re,div_le_iff₀ w.normSq_pos] at hτ
  linarith

theorem NormalizedLens.right_bij {g : ℂ → ℂ} (hg : NormalizedLens lensMark g) {μ : ℝ}
    (hcusp : ({g (-1),g 1} : Set ℂ) = {-(μ:ℂ),(μ:ℂ)})
    (hbase : ∀ z ∈ closedUpperQ, ‖g (compactify z)‖ = 1 ↔ z.im = 0) :
    BijOn (g ∘ compactify) (((↑):ℍ→ℂ) '' {z : ℍ | z ∈ Candidate.region ∧ 0 ≤ z.re})
      {w : ℂ | w ∈ punctures μ ∧ 0 ≤ w.im} := by
  have hl : (-1:ℂ) ∈ closure lens := by
    simpa using frontier_subset_closure (cap_mem (left_mem_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)))
  have hr : (1:ℂ) ∈ closure lens := by
    simpa using frontier_subset_closure (cap_mem (right_mem_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)))
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,⟨hz,hx⟩,rfl⟩
    have hc := Candidate.RightChart.closed_mem hz hx
    have hw := compactify_closed.mapsTo hc
    have hy := closure_upperDisk_iff.mp (hg.closed.mapsTo hw.1)
    refine ⟨⟨mem_disk.mpr (lt_of_le_of_ne hy.2 (fun he => z.im_pos.ne' ((hbase _ hc).mp he))),?_⟩,hy.1⟩
    rw [← hcusp]
    intro hp
    apply hw.2
    rcases hp with h | h
    · exact Or.inl (hg.closed.injOn hw.1 hl h)
    · exact Or.inr (hg.closed.injOn hw.1 hr h)
  · rintro _ ⟨z,⟨hz,hx⟩,rfl⟩ _ ⟨w,⟨hw,hy⟩,rfl⟩ he
    have hc := Candidate.RightChart.closed_mem hz hx
    have hd := Candidate.RightChart.closed_mem hw hy
    exact compactify_closed.injOn hc hd
      (hg.closed.injOn (compactify_closed.mapsTo hc).1 (compactify_closed.mapsTo hd).1 he)
  · intro y hy
    have hn := mem_disk.mp hy.1.1
    obtain ⟨w,hw,he⟩ := hg.closed.surjOn (closure_upperDisk_iff.mpr ⟨hy.2,hn.le⟩)
    have hne : w ∉ ({-1,1} : Set ℂ) := by
      intro hp
      apply hy.1.2
      rw [← hcusp,← he]
      rcases hp with h | h
      · exact Or.inl (congrArg g h)
      · exact Or.inr (congrArg g h)
    obtain ⟨z,hz,he'⟩ := compactify_closed.surjOn ⟨hw,hne⟩
    have eq : g (compactify z) = y := (congrArg g he').trans he
    have hi : 0 < z.im := lt_of_le_of_ne hz.2 fun h =>
      hn.ne (eq ▸ (hbase z hz).mpr h.symm)
    exact ⟨z,right_of_closed hz hi,eq⟩

end Goldberg.Barrier
