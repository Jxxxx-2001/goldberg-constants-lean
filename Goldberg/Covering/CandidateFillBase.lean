import Goldberg.Covering.CandidateFillMark
import Goldberg.Covering.BarrierRealDisk

/-! Boundary correspondence on the marked segment, proved by continuity,
injectivity, and two applications of the intermediate value theorem. -/
noncomputable section
namespace Goldberg.Barrier.NormalizedLens
open Set Complex
open scoped ComplexConjugate

theorem closed_bounds {w : ℂ} (hw : w ∈ closure upperDisk) :
    0 ≤ w.im ∧ ‖w‖ ≤ 1 := by
  have h : IsClosed {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ 1} :=
    (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_norm continuous_const)
  apply closure_minimal _ h hw
  intro z hz
  have hlt := hz.2
  rw [normSq_eq_norm_sq] at hlt
  exact ⟨hz.1.le,by nlinarith⟩

theorem in_disk {w : ℂ} (hi : 0 < w.im) (hn : ‖w‖ < 1) : w ∈ upperDisk := by
  refine ⟨hi,?_⟩
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

theorem edge_dichotomy {w : ℂ} (hw : w ∈ frontier upperDisk) :
    w.im = 0 ∨ ‖w‖ = 1 := by
  have hb := closed_bounds (frontier_subset_closure hw)
  by_contra! hn
  have ho : IsOpen upperDisk := by rw [upperDisk_graph]; exact upperDisk_pair.isOpen
  exact hw.2 (ho.interior_eq.symm ▸ in_disk (lt_of_le_of_ne hb.1 hn.1.symm)
    (lt_of_le_of_ne hb.2 hn.2))

theorem edge_both {w : ℂ} (hi : w.im = 0) (hn : ‖w‖ = 1) :
    w = 1 ∨ w = -1 := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [sq,sq,← normSq_apply,normSq_eq_norm_sq,hn,one_pow]
  have hr : w.re = 1 ∨ w.re = -1 := by
    rw [hi] at h
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases hr with hr|hr
  · exact Or.inl (Complex.ext hr hi)
  · right
    apply Complex.ext <;> simp [hr,hi]

variable {g : ℂ → ℂ} (hg : NormalizedLens lensMark g)
include hg

theorem base_cont : ContinuousOn (fun t : ℝ => g t) (Icc (-lensMark) lensMark) :=
  hg.cont.comp continuous_ofReal.continuousOn fun _ ht =>
    frontier_subset_closure (lens_base (abs_le.mpr ht))

theorem ends :
    (g lensMark = 1 ∧ g (-lensMark : ℝ) = -1) ∨
    (g lensMark = -1 ∧ g (-lensMark : ℝ) = 1) := by
  have hs := hg.symm (lensMark:ℂ) (frontier_subset_closure
    (lens_base (by rw [abs_of_pos lensMark_pos])))
  simp only [conj_ofReal] at hs
  rcases hg.at_pair with h | h
  · exact Or.inl ⟨h,by simp [hs,h]⟩
  · exact Or.inr ⟨h,by simp [hs,h]⟩

theorem base_only_ends {x : ℝ} (hx : |x| < lensMark)
    (hi : (g x).im = 0) (hn : ‖g x‖ = 1) : False := by
  have hp : (lensMark:ℂ) ∈ frontier lens := lens_base (by rw [abs_of_pos lensMark_pos])
  have hm : ((-lensMark : ℝ) : ℂ) ∈ frontier lens :=
    lens_base (by rw [abs_neg,abs_of_pos lensMark_pos])
  have he : g x = g lensMark ∨ g x = g (-lensMark : ℝ) := by
    rcases hg.ends with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k] <;>
      exact (by first | exact edge_both hi hn | exact (edge_both hi hn).symm)
  rcases he with h | h
  · exact (abs_lt.mp hx).2.ne (ofReal_injective (hg.edge.injOn (lens_base hx.le) hp h))
  · exact (abs_lt.mp hx).1.ne' (ofReal_injective (hg.edge.injOn (lens_base hx.le) hm h))

theorem base_open {x : ℝ} (hx : |x| < lensMark) :
    0 < (g x).im ∧ ‖g x‖ = 1 := by
  let F : ℝ → ℝ := fun t => (g t).im + ‖g t‖ - 1
  have hF : ContinuousOn F (Icc (-lensMark) lensMark) :=
    ((continuous_im.comp_continuousOn hg.base_cont).add hg.base_cont.norm).sub continuousOn_const
  have h0 : 0 < F 0 := by simp [F,hg.mark]
  have hp : 0 < F x := by
    by_contra! he
    have hs : Set.uIcc x 0 ⊆ Ioo (-lensMark) lensMark :=
      (convex_Ioo _ _).ordConnected.uIcc_subset (abs_lt.mp hx) (by
        exact ⟨neg_lt_zero.mpr lensMark_pos,lensMark_pos⟩)
    obtain ⟨t,ht,ht0⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
      (hF.mono (hs.trans Ioo_subset_Icc_self)) (show (0:ℝ) ∈ Icc (F x) (F 0) from ⟨he,h0.le⟩)
    have htx := abs_lt.mpr (hs ht)
    dsimp [F] at ht0
    rcases edge_dichotomy (hg.edge.mapsTo (lens_base htx.le)) with h|h
    · exact hg.base_only_ends htx h (by linarith)
    · exact hg.base_only_ends htx (by linarith) h
  dsimp [F] at hp
  have he := hg.edge.mapsTo (lens_base hx.le)
  have hn := (closed_bounds (frontier_subset_closure he)).2
  have hi : 0 < (g x).im := by linarith
  exact ⟨hi,(edge_dichotomy he).resolve_left hi.ne'⟩

theorem base_norm {x : ℝ} (hx : |x| ≤ lensMark) : ‖g x‖ = 1 := by
  rcases hx.eq_or_lt with h | h
  · rcases (abs_eq lensMark_pos.le).mp h with rfl | rfl <;>
      rcases hg.ends with ⟨h,k⟩ | ⟨h,k⟩ <;> simp only [h,k,norm_neg,norm_one]
  exact (hg.base_open h).2

end Goldberg.Barrier.NormalizedLens
