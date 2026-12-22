import Goldberg.Covering.CandidateFillDeck
import Goldberg.Covering.CandidateFillInterior
import Goldberg.Monodromy.TwoPointExtension
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! Recover both cusp charts directly from the subgroup quotient. -/
noncomputable section
open Set Topology UpperHalfPlane Filter Function
open scoped Manifold
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg.CandidateFill

variable {μ : ℝ} {q : ℍ → punctures μ} {h u v : ℂ → ℂ}

theorem param_surj {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w ∈ disk) (hn : w ≠ 0) :
    ∃ τ : ℍ, Function.Periodic.qParam d (τ:ℂ) = w := by
  let τ : ℍ := ⟨Function.Periodic.invQParam d w,
    Periodic.im_invQParam_pos_of_norm_lt_one hd (mem_disk.mp hw) hn⟩
  exact ⟨τ,Periodic.qParam_right_inv hd.ne' hn⟩

theorem chart {d : ℝ} (hd : 0 < d) {Q : ℍ → ℂ}
    (hp : ∀ τ : ℍ, Q (d +ᵥ τ) = Q τ)
    (ha : MDiff Q) (hm : ∀ τ, Q τ ∈ disk) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ∈ disk ∧
      ∀ τ : ℍ, u (Periodic.qParam d (τ:ℂ)) = Q τ := by
  have hb : IsBoundedAtImInfty Q :=
    isBoundedAtImInfty_iff.mpr ⟨1,0,fun τ _ => (mem_disk.mp (hm τ)).le⟩
  have he := periodic_comp_ofComplex hp
  have hh : DifferentiableOn ℂ (cuspFunction d Q) disk :=
    differentiableOn_cuspFunction_ball hd he ha hb
  have hq (τ : ℍ) : cuspFunction d Q (Periodic.qParam d (τ:ℂ)) = Q τ :=
    eq_cuspFunction τ hd.ne' he
  have hmaps : MapsTo (cuspFunction d Q) (disk \ {0}) disk := by
    intro w hw
    obtain ⟨τ,rfl⟩ := param_surj hd hw.1 hw.2
    rw [hq]
    exact hm _
  obtain ⟨u,heu,hu,hmu⟩ := TwoPoint.fill_puncture disk_open disk_zero (hh.mono sdiff_subset) hmaps
  refine ⟨u,hu.analyticAt (disk_open.mem_nhds disk_zero),hmu disk_zero,fun τ => ?_⟩
  exact (heu ⟨mem_disk.mpr (Periodic.norm_qParam_lt_one hd τ.im_pos),
    Complex.exp_ne_zero _⟩).trans (hq τ)

/-- No analyticity of the center coordinate in the quotient disk is presupposed. -/
structure Charts (μ : ℝ) (h u v : ℂ → ℂ) : Prop where
  au : AnalyticAt ℂ u 0
  av : AnalyticAt ℂ v 0
  iu : u 0 ∈ disk
  iv : v 0 ∈ disk
  left : ∀ w ∈ disk, w ≠ 0 →
    u w ∈ punctures μ ∧ h (u w) = cuspLambda (w^2) ∧ u (-w) ≠ u w
  right : ∀ w ∈ disk, w ≠ 0 →
    v w ∈ punctures μ ∧ h (v w) = 1 - cuspLambda w

theorem charts (hq : IsQuotientCoveringMap q H₂) (hd : MDiff (coord q))
    (he : ∀ τ, h (coord q τ) = lambdaRatio τ) :
    ∃ u v, Charts μ h u v := by
  obtain ⟨u,hu,hu0,heu⟩ := chart (by norm_num : (0:ℝ)<4)
    (fun τ => congrArg Subtype.val (zero_period hq τ)) hd (fun τ => (q τ).property.1)
  let S : ℍ → ℍ := fun τ => ModularGroup.S • τ
  have hS : MDiff S := by
    exact UpperHalfPlane.mdifferentiable_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
      (by rw [Matrix.SpecialLinearGroup.det_mapGL]; exact zero_lt_one)
  have hd' : MDiff (coord q ∘ S) := hd.comp hS
  obtain ⟨v,hv,hv0,hev⟩ := chart (by norm_num : (0:ℝ)<2)
    (fun τ => congrArg Subtype.val (one_period hq τ)) hd' (fun τ => (q (S τ)).property.1)
  refine ⟨u,v,hu,hv,hu0,hv0,?_,?_⟩
  · intro w hw hn
    obtain ⟨τ,rfl⟩ := param_surj (by norm_num : (0:ℝ)<4) hw hn
    rw [heu,he,quarter_nome_sq,cuspLambda_nome,← quarter_nome_neg,heu]
    exact ⟨(q τ).property,rfl,fun e => half_period_ne hq τ (Subtype.ext e)⟩
  · intro w hw hn
    obtain ⟨τ,rfl⟩ := param_surj (by norm_num : (0:ℝ)<2) hw hn
    rw [hev,Function.comp_apply,he]
    exact ⟨(q (S τ)).property,(lambdaRatio_S τ).trans (congrArg (1 - ·) (cuspLambda_nome τ).symm)⟩

theorem Charts.endpoints (hc : Charts μ h u v)
    (hd : AnalyticOnNhd ℂ h (punctures μ))
    (ho : ∀ w ∈ punctures μ, h w ≠ 0 ∧ h w ≠ 1) :
    u 0 ∈ ({-(μ:ℂ),(μ:ℂ)} : Set ℂ) ∧ v 0 ∈ ({-(μ:ℂ),(μ:ℂ)} : Set ℂ) ∧ u 0 ≠ v 0 := by
  have hl := cuspLambda_hasDerivAt_zero.continuousAt.tendsto
  rw [cuspLambda_zero] at hl
  have hu : Tendsto (h ∘ u) (𝓝[≠] 0) (𝓝 0) := by
    have hp : Tendsto (fun w : ℂ => w^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[≠] (0:ℂ) ≤ 𝓝 0)).pow 2)
    exact (hl.comp hp).congr' (near_zero.mono fun w hw => (hc.left w hw.1 hw.2).2.1.symm)
  have hv : Tendsto (h ∘ v) (𝓝[≠] 0) (𝓝 1) := by
    have hv' : Tendsto (fun w => 1 - cuspLambda w) (𝓝[≠] 0) (𝓝 (1:ℂ)) := by
      simpa using (tendsto_const_nhds (x := (1:ℂ))).sub (hl.mono_left nhdsWithin_le_nhds)
    exact hv'.congr' (near_zero.mono fun w hw => (hc.right w hw.1 hw.2).2.symm)
  have eu := cusp_endpoint hd ho hc.au hc.iu (.inl rfl) hu
  have ev := cusp_endpoint hd ho hc.av hc.iv (.inr rfl) hv
  refine ⟨eu,ev,?_⟩
  have hu' := transfer_limit hc.au (near_zero.mono fun w hw e =>
    (hc.left w hw.1 hw.2).1.2 (e.symm ▸ eu)) hu
  have hv' := transfer_limit hc.av (near_zero.mono fun w hw e =>
    (hc.right w hw.1 hw.2).1.2 (e.symm ▸ ev)) hv
  intro e
  rw [e] at hu'
  exact zero_ne_one (tendsto_nhds_unique hu' hv')

end Goldberg.CandidateFill
