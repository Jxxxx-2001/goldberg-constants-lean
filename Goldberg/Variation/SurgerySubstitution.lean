import Goldberg.Variation.SurgeryModel

/-! The normalized substitution has identity derivative as soon as
its scalar evaluations agree with the holomorphic composition and
separate points. -/
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Goldberg.Surgery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set ℂ} {F G : E → E} {f g : ℂ → ℂ} {z : E}
variable {e eval : ℂ → E →L[ℝ] ℂ}

theorem substitution_derivative (hf : ∀ w ∈ S, DifferentiableAt ℂ f w)
    (hF : DifferentiableAt ℝ F z) (hz : ∀ w ∈ S, e w z = w)
    (hn : ∀ w ∈ S, ∀ v, eval w v = deriv f w * e w v)
    (ha : ∀ᶠ u in 𝓝 z, ∀ w ∈ S, eval w (F u) = f (e w u))
    (hsep : ∀ v v' : E, (∀ w ∈ S, eval w v = eval w v') → v = v') :
    HasFDerivAt F (.id ℝ E) z := by
  suffices hd : fderiv ℝ F z = .id ℝ E by
    rw [← hd]
    exact hF.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  apply hsep
  intro w hw
  let p : ℝ → E := fun t => z + t • v
  have hp : HasDerivAt p v 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have h0 : p 0 = z := by simp [p]
  have hF' : HasFDerivAt F (fderiv ℝ F z) (p 0) := by rw [h0]; exact hF.hasFDerivAt
  have hl := (eval w).hasFDerivAt.comp_hasDerivAt 0 (hF'.comp_hasDerivAt 0 hp)
  have hr : HasDerivAt f (deriv f w) ((e w ∘ p) 0) := by
    rw [Function.comp_apply,h0,hz w hw]
    exact (hf w hw).hasDerivAt
  have hr' := hr.comp 0 ((e w).hasFDerivAt.comp_hasDerivAt 0 hp)
  have he : eval w ∘ F ∘ p =ᶠ[𝓝 0] f ∘ e w ∘ p := by
    have ht : Tendsto p (𝓝 0) (𝓝 z) := h0 ▸ hp.continuousAt.tendsto
    filter_upwards [ht.eventually ha] with t h
    exact h w hw
  rw [hn w hw (ContinuousLinearMap.id ℝ E v),ContinuousLinearMap.id_apply]
  exact hl.unique (hr'.congr_of_eventuallyEq he)

theorem trace_readout (β : ℂ) (q : E) {B : E} {L : E →L[ℝ] E} {out : ℂ → E →L[ℝ] ℂ}
    (hz : ∀ w ∈ S, e w z = w)
    (hB : ∀ w ∈ S, e w B = fieldB β w)
    (hL : ∀ w ∈ S, ∀ v, e w (L v) = out w v)
    (ha : ∀ᶠ u in 𝓝 z, ∀ w ∈ S, eval w (F u) = f (e w u)) :
    ∀ᶠ x in 𝓝 ((0:ℝ),(0:E)), ∀ w ∈ S,
      eval w (F (traceMap (shrink β q) z B L x)) = f (chartValue β q out x w) := by
  have ht : Tendsto (traceMap (shrink β q) z B L) (𝓝 (0,0)) (𝓝 z) := by
    simpa using (traceMap_analytic (shrink β q) z B L).continuousAt.tendsto
  filter_upwards [ht.eventually ha] with x hx
  intro w hw
  rw [hx w hw]
  simp only [traceMap,map_add,map_smul,hz w hw,hB w hw,hL w hw,chartValue,exterior,shrink,
    add_assoc]

end Goldberg.Surgery
