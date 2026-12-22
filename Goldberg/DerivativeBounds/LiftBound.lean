import Goldberg.DerivativeBounds.LiftBoundLocal
import Mathlib.Analysis.Normed.Group.Bounded

/-! Propagation of compact range from a moving compact anchor. -/
noncomputable section
open Set Metric Filter UpperHalfPlane
open scoped Topology
open BelgianChocolate.ModularLambdaRatio

namespace Goldberg
namespace LiftBound
variable {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ}

/-- Any chosen sheet over x can be transported to some sheet over y at a
bounded cost independent of the family member. -/
def Reaches (F : ι → ℂ → ℂ) (x y : ℂ) (r : ℝ) : Prop :=
  ∀ i : ι, ∀ v : ℍ, lambdaRatio v = F i x →
    ∃ u : ℍ, lambdaRatio u = F i y ∧ dist v u ≤ r

theorem Reaches.refl (F : ι → ℂ → ℂ) (x : ℂ) : Reaches F x x 0 :=
  fun _ v hv => ⟨v,hv,(dist_self _).le⟩

theorem Reaches.trans {x y z : ℂ} {r s : ℝ} (h : Reaches F x y r) (h' : Reaches F y z s) :
    Reaches F x z (r+s) := by
  intro i v hv
  obtain ⟨u,hu,hd⟩ := h i v hv
  obtain ⟨t,ht,he⟩ := h' i u hu
  exact ⟨t,ht,(dist_triangle v u t).trans (add_le_add hd he)⟩

theorem Reaches.mono {x y : ℂ} {r s : ℝ} (h : Reaches F x y r) (hrs : r ≤ s) :
    Reaches F x y s := by
  intro i v hv
  obtain ⟨u,hu,hd⟩ := h i v hv
  exact ⟨u,hu,hd.trans hrs⟩

/-- Local transport across a neighborhood, using a ball centered at the
actual anchor rather than the center of the neighborhood. -/
theorem nearby (ho : IsOpen U) (hh : ∀ n, DifferentiableOn ℂ (F n) U)
    (hm : ∀ n, MapsTo (F n) U ({0,1}ᶜ : Set ℂ)) {p : ℂ} (hp : p ∈ U) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ z ∈ V, ∀ w ∈ V, Reaches F z w jump := by
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  have hlocal : ball p (r/5) ⊆ U := (ball_subset_ball (by linarith : r/5 ≤ r)).trans hru
  refine ⟨ball p (r/5), ball_mem_nhds _ (by linarith), hlocal, ?_⟩
  intro z hz w hw i v hv
  have h1 := mem_ball.mp hz
  have h2 := mem_ball.mp hw
  have hsub : ball z (4*r/5) ⊆ U := by
    intro y hy
    apply hru
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y z p]
  have hdist : dist w z ≤ 4*r/5/2 := by
    linarith [dist_triangle w p z,dist_comm p z]
  obtain ⟨g,h0,hg,he⟩ := lift_ball (by linarith : 0 < 4*r/5) ((hh i).mono hsub)
    ((hm i).mono_left hsub) hv
  have hs := schwarz_half (by linarith : 0 < 4*r/5) g hg hdist
  rw [h0,dist_comm] at hs
  exact ⟨g w,he w (mem_ball.mpr (by linarith)),hs⟩

theorem reaches_one (ho : IsOpen U) (hp : IsPreconnected U)
    (hh : ∀ n, DifferentiableOn ℂ (F n) U)
    (hm : ∀ n, MapsTo (F n) U ({0,1}ᶜ : Set ℂ)) {p : ℂ} (hpu : p ∈ U) :
    ∀ x ∈ U, ∃ r, Reaches F x p r := by
  let S := {x : ℂ | x ∈ U ∧ ∃ r, Reaches F x p r}
  have hs : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,r,h⟩
    obtain ⟨V,hV,hvu,ht⟩ := nearby ho hh hm hx
    exact mem_of_superset hV fun y hy =>
      ⟨hvu hy, jump+r, (ht y hy x (mem_of_mem_nhds hV)).trans h⟩
  have hcl : closure S ∩ U ⊆ S := by
    rintro x ⟨hc,hx⟩
    obtain ⟨V,hV,_,ht⟩ := nearby ho hh hm hx
    obtain ⟨y,hy,_,r,h⟩ := mem_closure_iff_nhds.mp hc V hV
    exact ⟨hx,jump+r,(ht x (mem_of_mem_nhds hV) y hy).trans h⟩
  have hps : (U ∩ S).Nonempty := ⟨p,hpu,hpu,0,Reaches.refl F p⟩
  exact fun _ hx => (hp.subset_of_closure_inter_subset hs hps hcl hx).2

/-- A compact anchor set gives a single uniform transport cost. -/
theorem reaches_compact (ho : IsOpen U) (hp : IsPreconnected U)
    (hh : ∀ n, DifferentiableOn ℂ (F n) U)
    (hm : ∀ n, MapsTo (F n) U ({0,1}ᶜ : Set ℂ))
    {L : Set ℂ} (hl : IsCompact L) (hlu : L ⊆ U) {p : ℂ} (hpu : p ∈ U) :
    ∃ r, ∀ x ∈ L, Reaches F x p r := by
  let V (r : ℝ) := interior {x | Reaches F x p r}
  have hmV : Monotone V := fun _ _ h => interior_mono (fun _ h' => Reaches.mono h' h)
  have hv : L ⊆ ⋃ r, V r := by
    intro x hx
    obtain ⟨r,h⟩ := reaches_one ho hp hh hm hpu x (hlu hx)
    obtain ⟨W,hW,_,ht⟩ := nearby ho hh hm (hlu hx)
    refine mem_iUnion.mpr ⟨jump+r,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset hW fun y hy => (ht y hy x (mem_of_mem_nhds hW)).trans h
  obtain ⟨r,hr⟩ := hl.elim_directed_cover V (fun _ => isOpen_interior) hv hmV.directed_le
  exact ⟨r,fun _ hx => interior_subset (hr hx)⟩

/-- Compact subsets of the twice-punctured plane lift into a bounded
hyperbolic ball, with no continuous section assumed on K. -/
theorem compact_lifts (o : ℍ) {K : Set ℂ} (hk : IsCompact K) (hku : K ⊆ ({0,1}ᶜ : Set ℂ)) :
    ∃ r : ℝ, K ⊆ lambdaRatio '' ball o r := by
  let V := fun r : ℝ => lambdaRatio '' ball o r
  have hm : Monotone V := fun _ _ h => image_mono (ball_subset_ball h)
  apply hk.elim_directed_cover V (fun _ => lambdaRatio_isOpenMap _ isOpen_ball) _ hm.directed_le
  intro y hy
  obtain ⟨v,hv⟩ := lambdaPunctured_quotientCovering.surjective ⟨y,hku hy⟩
  exact mem_iUnion.mpr ⟨dist v o + 1, v, mem_ball.mpr (by linarith), congrArg Subtype.val hv⟩

end LiftBound

open LiftBound

/-- A moving good point in a compact subset suffices to keep the entire
family uniformly away from all punctures locally. -/
theorem lift_compact {ι : Type*} {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    (F : ι → ℂ → ℂ) (hh : ∀ n, DifferentiableOn ℂ (F n) U)
    (hm : ∀ n, MapsTo (F n) U ({0,1}ᶜ : Set ℂ)) {L K : Set ℂ}
    (hl : IsCompact L) (hlu : L ⊆ U) (hk : IsCompact K) (hku : K ⊆ ({0,1}ᶜ : Set ℂ))
    (hF : ∀ n, ∃ z ∈ L, F n z ∈ K) : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ S : Set ℂ, IsCompact S ∧
      S ⊆ ({0,1}ᶜ : Set ℂ) ∧ ∀ n, MapsTo (F n) V S := by
  intro p hpu
  obtain ⟨o⟩ := (inferInstance : Nonempty ℍ)
  obtain ⟨r,hr⟩ := compact_lifts o hk hku
  obtain ⟨s,hs⟩ := reaches_compact ho hp hh hm hl hlu hpu
  obtain ⟨V,hV,_,ht⟩ := nearby ho hh hm hpu
  let T := closedBall o (s+jump+r)
  have hT : IsCompact T := isCompact_closedBall _ _
  refine ⟨V,hV,lambdaRatio '' T,hT.image lambdaRatio_mdifferentiable.continuous,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact (lambdaPunctured v).property
  intro i w hw
  obtain ⟨z,hz,hz'⟩ := hF i
  obtain ⟨v,hv,he⟩ := hr hz'
  obtain ⟨u,hu,hd⟩ := ((hs z hz).trans (ht p (mem_of_mem_nhds hV) w hw)) i v he
  refine ⟨u,mem_closedBall.mpr ?_,hu⟩
  rw [dist_comm v u] at hd
  exact (dist_triangle u v o).trans (add_le_add hd (mem_ball.mp hv).le)

set_option maxHeartbeats 400000 in
/-- Local boundedness on a connected open set for a family omitting 0 and 1. -/
theorem lift_bound {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    (F : ℕ → ℂ → ℂ) (hh : ∀ n, DifferentiableOn ℂ (F n) U)
    (hm : ∀ n, MapsTo (F n) U ({0,1}ᶜ : Set ℂ)) {L K : Set ℂ}
    (hl : IsCompact L) (hlu : L ⊆ U) (hk : IsCompact K) (hku : K ⊆ ({0,1}ᶜ : Set ℂ))
    (hF : ∀ n, ∃ z ∈ L, F n z ∈ K) :
    ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ C : ℝ, ∀ n, ∀ w ∈ V, ‖F n w‖ ≤ C := by
  intro p hpu
  obtain ⟨V,hV,S,hS,_,hs⟩ := lift_compact ho hp F hh hm hl hlu hk hku hF p hpu
  obtain ⟨C,hC⟩ := hS.bddAbove_image (f := fun w : ℂ => ‖w‖) continuous_norm.continuousOn
  exact ⟨V,hV,C,fun i w hw => hC (show ‖F i w‖ ∈ (fun z : ℂ => ‖z‖) '' S from
    ⟨F i w,hs i hw,rfl⟩)⟩

end Goldberg
