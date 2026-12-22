import Goldberg.Definitions.HurwitzLog

/-! A positive winding in a small punctured disc gives an actual power of
a peripheral loop with the prescribed deck label, after any base change. -/
noncomputable section
open Set UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg.Outer
open TwoPoint

namespace LogLoop

set_option maxHeartbeats 900000 in
theorem one_turn (B : Bool) {d : Omega} (δ : Path d d)
    (hs : ‖coord B d‖ < 1) (he : ∀ t, coord B (δ t) = coord B d * positiveTurn t) :
    ∃ v : L, proj B v = d ∧ Realizes B δ v (move v 1) := by
  have hn : coord B d ≠ 0 := by
    cases B
    · exact sub_ne_zero.mpr (fun he => d.property (Or.inr he.symm))
    · exact fun he => d.property (Or.inl he)
  let v : L := ⟨Complex.log (coord B d),by
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr hn) hs⟩
  have hv : Complex.exp v.val = coord B d := Complex.exp_log hn
  let p : Path v (move v 1) :=
    { toFun := fun t => ⟨v.val + (t:ℝ) * T,by simpa [T,Complex.mul_re] using v.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [move]) }
  refine ⟨v,proj_eq hv,p,fun t => proj_eq ?_⟩
  change Complex.exp (v.val + (t:ℝ) * T) = _
  rw [Complex.exp_add,hv,he,positiveTurn]
  rw [show ((t:ℝ):ℂ)*T = 2*Real.pi*(t:ℝ)*Complex.I by unfold T; ring]

theorem labeled_turn (B : Bool) (a : Omega) :
    ∃ (d : Omega) (δ : Path d d) (v : L),
      proj B v = d ∧ Realizes B δ v (move v 1) ∧
      ∀ (s : Path a d) (α : Path a a), ((s.trans δ).trans s.symm).Homotopic α →
        HasPeripheralLabel α (if B then zeroCuspDeck else oneCuspDeck) := by
  obtain ⟨Y,hY⟩ := tailed_positiveCircles_peripheralLabels
  let τ : ℍ := ⟨⟨0,|Y|+1⟩,show 0 < |Y|+1 by positivity⟩
  obtain ⟨h₀,h₁,hz,ho⟩ := hY τ (show Y ≤ |Y|+1 by linarith [le_abs_self Y])
  cases B
  · let d := lambdaPunctured (ModularGroup.S • τ)
    let δ := positiveOneCircle d h₁
    have he (t) : coord false (δ t) = coord false d * positiveTurn t := by
      change 1 - (positiveOneCircle d h₁ t : ℂ) = (1 - (d:ℂ)) * positiveTurn t
      rw [positiveOneCircle_coe d h₁ t]
      ring
    obtain ⟨v,hv,hr⟩ := one_turn false δ h₁ he
    exact ⟨d,δ,v,hv,hr,ho⟩
  · let d := lambdaPunctured τ
    let δ := positiveZeroCircle d h₀
    obtain ⟨v,hv,hr⟩ := one_turn true δ h₀ (fun _ => rfl)
    exact ⟨d,δ,v,hv,hr,hz⟩

theorem tail_hom {b c d : Omega} (s : Path b c) (t : Path c d) (p : Path d d) :
    (((s.trans t).trans p).trans (s.trans t).symm).Homotopic
      ((s.trans ((t.trans p).trans t.symm)).trans s.symm) := by
  rw [Path.trans_symm]
  exact ((Path.Homotopic.trans_assoc _ _ _).symm).trans
    (((Path.Homotopic.trans_assoc s t p).hcomp (Path.Homotopic.refl t.symm)).trans
      (Path.Homotopic.trans_assoc _ _ _ ) |>.hcomp (Path.Homotopic.refl s.symm))

end LogLoop
open LogLoop

theorem peripheral_power {b c : Omega} (tail : Path b c) (γ : Path c c)
    (isZero : Bool) (n : ℕ) (φ : unitInterval → ℂ) (hc : Continuous φ)
    (hr : ∀ t, (φ t).re < 0)
    (he : ∀ t, Complex.exp (φ t) = if isZero then (γ t : ℂ) else 1 - (γ t : ℂ))
    (hp : φ 1 - φ 0 = n * (2 * Real.pi * Complex.I)) :
    ∃ α : Path b b, HasPeripheralLabel α (if isZero then zeroCuspDeck else oneCuspDeck) ∧
      classOf ((tail.trans γ).trans tail.symm) = classOf α ^ n := by
  let u : L := ⟨φ 0,hr 0⟩
  let p : Path u (move u n) :=
    { toFun := fun t => ⟨φ t,hr t⟩
      continuous_toFun := hc.subtype_mk _
      source' := rfl
      target' := Subtype.ext (by
        change φ 1 = φ 0 + n*T
        rw [add_comm]
        exact sub_eq_iff_eq_add.mp hp) }
  have hγ : LogLoop.Realizes isZero γ u (move u n) :=
    ⟨p,fun t => proj_eq (he t)⟩
  have hu : proj isZero u = c := (proj_eq (z := γ 0) (u := u) (B := isZero) (he 0)).trans γ.source
  obtain ⟨d,δ,v,hv,hδ,hl⟩ := labeled_turn isZero b
  obtain ⟨s,hs⟩ := bridge hu hv
  let β := (s.trans δ).trans s.symm
  have hβ : LogLoop.Realizes isZero β u (move u 1) := (hs.trans hδ).trans (hs.symm.shift 1)
  obtain ⟨q,hq,heq⟩ := hβ.power n
  have he' : classOf γ = classOf β ^ n := (class_eq (hγ.hom hq)).trans heq
  refine ⟨(tail.trans β).trans tail.symm,hl (tail.trans s) _ (tail_hom tail s δ),?_⟩
  rw [class_tail,class_tail,he',map_pow]

end Goldberg.Outer
