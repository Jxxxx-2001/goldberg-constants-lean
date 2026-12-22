import Goldberg.Covering.BarrierRealGraphs

/-! A parametrization of the boundary by the unit circle. -/
noncomputable section
namespace Goldberg.Barrier.GraphPair
open Complex Set TauCeti Metric

def edge (f g : ℝ → ℝ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then point z.re (g z.re) else point z.re (f z.re)

private theorem on_circle {z : ℂ} :
    z ∈ sphere (0:ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [mem_sphere,dist_zero_right,sq,sq,← normSq_apply, normSq_eq_norm_sq]
  exact ⟨fun h => by rw [h,one_pow],fun h => by
    nlinarith [norm_nonneg z]⟩

private theorem circle_re {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) :
    z.re ∈ Icc (-1:ℝ) 1 := by
  rw [mem_sphere, dist_zero_right] at hz
  exact abs_le.mp ((abs_re_le_norm z).trans hz.le)

variable {f g : ℝ → ℝ} (h : GraphPair f g)
include h

private theorem on_axis {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) (hi : z.im = 0) :
    f z.re = g z.re := by
  rcases h.alternatives (circle_re hz) with ⟨⟨hl,hr⟩,_⟩|he
  · have hs := on_circle.mp hz
    rw [hi] at hs
    nlinarith
  exact he

theorem edge_continuous : ContinuousOn (edge f g) (sphere (0:ℂ) 1) := by
  have hf := h.lo
  have hg := h.hi
  unfold edge
  apply ContinuousOn.if
  · intro z hz
    have he : (0:ℝ) = z.im := frontier_le_subset_eq continuous_const continuous_im hz.2
    rw [h.on_axis hz.1 he.symm]
  · unfold point; fun_prop
  · unfold point; fun_prop

private theorem edge_aux {z w : ℂ} (_hz : z ∈ sphere (0:ℂ) 1) (hw : w ∈ sphere (0:ℂ) 1)
    (he : edge f g z = edge f g w) (hi : 0 ≤ z.im) (hj : w.im < 0) : False := by
  rw [edge,edge,ite_eq_left hi,ite_eq_right hj.not_ge] at he
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp only [point_re,point_im] at hx hy
  rw [hx] at hy
  have ha := circle_re hw
  have hl : w.re ∈ Ioo (-1:ℝ) 1 := by
    have hs := on_circle.mp hw
    constructor <;> nlinarith [ha.1,ha.2]
  exact (h.sep _ hl).ne hy.symm

theorem edge_inj : InjOn (edge f g) (sphere (0:ℂ) 1) := by
  intro z hz w hw he
  have hx := congrArg Complex.re he
  have hr : ∀ u : ℂ, (edge f g u).re = u.re := by
    intro u; unfold edge; split <;> simp
  rw [hr,hr] at hx
  refine Complex.ext hx ?_
  have hs := on_circle.mp hz
  rw [hx] at hs
  rcases le_or_gt 0 z.im with hi|hi <;> rcases le_or_gt 0 w.im with hj|hj
  · nlinarith [on_circle.mp hw]
  · exact (h.edge_aux hz hw he hi hj).elim
  · exact (h.edge_aux hw hz he.symm hj hi).elim
  · nlinarith [on_circle.mp hw]

theorem edge_image : edge f g '' sphere (0:ℂ) 1 = frontier (region f g) := by
  ext z
  rw [h.frontier_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩
    unfold edge
    split <;> simp [circle_re hw]
  rintro ⟨hx,hy⟩
  let y := Real.sqrt (1-z.re^2)
  have hsq : y^2 = 1-z.re^2 := Real.sq_sqrt (by nlinarith [hx.1,hx.2])
  have hp : 0 ≤ y := Real.sqrt_nonneg _
  rcases hy with hl|hu
  · have hw : point z.re (-y) ∈ sphere (0:ℂ) 1 := by
      rw [on_circle,point_im,point_re,neg_sq,hsq]; ring
    refine ⟨_,hw,?_⟩
    rw [edge,point_im,point_re]
    split
    · have e := h.on_axis hw (by rw [point_im]; linarith)
      rw [point_re] at e
      rw [← e,← hl,point_eta]
    rw [← hl,point_eta]
  · refine ⟨point z.re y,?_,?_⟩
    · rw [on_circle,point_im,point_re,hsq]; ring
    rw [edge,point_im,point_re,ite_eq_left hp,← hu,point_eta]

theorem jordan : IsJordanDomain (region f g) := by
  refine ⟨h.isOpen,h.isConnected,h.isBounded,?_⟩
  rw [← h.edge_image]
  exact (isJordanCurve_sphere _ (by norm_num : (0:ℝ)<1)).image h.edge_continuous h.edge_inj

end Goldberg.Barrier.GraphPair
