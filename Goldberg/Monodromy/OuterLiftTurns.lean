import Goldberg.Monodromy.OuterLiftLoop
import Mathlib.Topology.LocallyConstant.Basic

/-! Logarithm increments for the two peripheral generators of the modular covering. -/
noncomputable section
set_option maxHeartbeats 900000
namespace Goldberg.Outer
open Set UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus
open scoped MatrixGroups

theorem exp_sub_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {u v : X → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t, Complex.exp (u t) = Complex.exp (v t)) (t s : X) :
    u t - v t = u s - v s := by
  let S := Complex.exp ⁻¹' ({1} : Set ℂ)
  have : DiscreteTopology S :=
    (Complex.isCoveringMapOn_exp 1 (show (1 : ℂ) ∈ ({0} : Set ℂ)ᶜ from one_ne_zero)).discreteTopology_fiber
  have hd : ∀ t, u t - v t ∈ S := by
    intro t
    change Complex.exp (u t - v t) = 1
    rw [Complex.exp_sub,h t,div_self (Complex.exp_ne_zero _)]
  let w : X → S := fun t => ⟨u t - v t,hd t⟩
  have hw : Continuous w := (hu.sub hv).subtype_mk hd
  exact congrArg Subtype.val (((IsLocallyConstant.iff_continuous w).mpr hw).apply_eq_of_preconnectedSpace t s)

def coord (b : Bool) (x : Omega) : ℂ := if b then (x:ℂ) else 1 - (x:ℂ)

theorem continuous_coord (b : Bool) : Continuous (coord b) := by
  cases b
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

theorem coord_ne (b : Bool) (x : Omega) : coord b x ≠ 0 := by
  intro h
  apply x.property
  cases b
  · exact Or.inr (sub_eq_zero.mp h).symm
  · exact Or.inl h

def LambdaLog (b : Bool) (L : C(ℍ,ℂ)) : Prop :=
  ∀ z, Complex.exp (L z) = coord b (lambdaPunctured z)

theorem lambda_log_exists (b : Bool) : ∃ L : C(ℍ,ℂ), LambdaLog b L := by
  let f : C(ℍ,ℂ) :=
    ⟨coord b ∘ lambdaPunctured,(continuous_coord b).comp lambdaPunctured_quotientCovering.continuous⟩
  have hn : ∀ x : ℍ, f x ≠ 0 := fun x => coord_ne b _
  obtain ⟨L,⟨_,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (Complex.exp_log (hn UpperHalfPlane.I)) (fun x => hn x)
  exact ⟨L,fun z => congrFun he z⟩

variable {b : Bool} {L : C(ℍ,ℂ)}

theorem LambdaLog.increment_at (hl : LambdaLog b L)
    {g : SL(2,ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 2) (x y : ℍ) :
    L (g • x) - L x = L (g • y) - L y := by
  let d : Deck := ⟨sl2zToPSL2R g,g,hg,rfl⟩
  have hd (p : ℍ) : d • p = g • p := by
    rw [Subgroup.smul_def]
    exact sl2zToPSL2R_smul g p
  rw [← hd x, ← hd y]
  apply exp_sub_const (L.continuous.comp (lambdaPunctured_quotientCovering.continuous_const_smul d))
    L.continuous
  intro t
  simp only [Function.comp_apply,hl _,lambdaPunctured_quotientCovering.map_smul]

theorem LambdaLog.monodromy (hl : LambdaLog b L) (x : ℍ)
    (γ : Path (lambdaPunctured x) (lambdaPunctured x))
    (T : unitInterval → ℂ) (ht : Continuous T)
    (he : ∀ t, Complex.exp (T t) = coord b (γ t)) :
    L (lambdaPunctured_isCoveringMap.monodromy (.mk γ) ⟨x,rfl⟩) - L x = T 1 - T 0 := by
  let Γ := lambdaPunctured_isCoveringMap.liftPath γ x γ.source
  have hΓ (t : unitInterval) : lambdaPunctured (Γ t) = γ t :=
    congrFun (lambdaPunctured_isCoveringMap.liftPath_lifts _ _ _) t
  have he' (t : unitInterval) : Complex.exp ((L ∘ Γ) t) = Complex.exp (T t) := by
    rw [Function.comp_apply,hl _,hΓ,he]
  have hv := exp_sub_const (L.continuous.comp Γ.continuous) ht he' 1 0
  have h₀ : Γ 0 = x := lambdaPunctured_isCoveringMap.liftPath_zero _ _ _
  change L (Γ 1) - T 1 = L (Γ 0) - T 0 at hv
  rw [h₀] at hv
  change L (Γ 1) - L x = T 1 - T 0
  exact sub_eq_sub_iff_sub_eq_sub.mp hv

theorem turn_log {x : Omega} {d : Bool} {γ : Path x x}
    (h : ‖coord d x‖ < 1)
    (he : ∀ t, coord d (γ t) = coord d x * positiveTurn t)
    (b : Bool) :
    ∃ T : unitInterval → ℂ, Continuous T ∧ (∀ t, Complex.exp (T t) = coord b (γ t)) ∧
      T 1 - T 0 = if b = d then period else 0 := by
  by_cases hb : b = d
  · subst b
    refine ⟨fun t => Complex.log (coord d x) + ↑(t:ℝ) * period, continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const), ?_, ?_⟩
    · intro t
      rw [Complex.exp_add,Complex.exp_log (coord_ne d x),he]
      unfold positiveTurn period
      congr 2
      ring
    simp
  have hv (t : unitInterval) : coord b (γ t) = 1 - coord d (γ t) := by
    cases b <;> cases d <;> simp [coord] at hb ⊢
  have hs (t : unitInterval) : coord b (γ t) ∈ Complex.slitPlane := by
    rw [hv,he]
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re,Complex.one_re,sub_pos]
    apply (Complex.re_le_norm _).trans_lt
    rwa [norm_mul,norm_positiveTurn,mul_one]
  refine ⟨fun t => Complex.log (coord b (γ t)),
    ((continuous_coord b).comp γ.continuous).clog hs, fun _ => Complex.exp_log (coord_ne _ _), ?_⟩
  simp [hb]

theorem LambdaLog.generator_steps (hl : LambdaLog b L) (x : ℍ) :
    L (zeroGenerator • x) - L x = (if b = true then period else 0) ∧
    L (oneGenerator • x) - L x = (if b = false then period else 0) := by
  obtain ⟨Y,hy⟩ := positiveCircles_monodromy
  let p : ℍ := ⟨⟨0,|Y|+1⟩,by change (0:ℝ) < |Y| + 1; positivity⟩
  obtain ⟨h₀,h₁,ha,hb⟩ := hy p (by change Y ≤ |Y|+1; linarith [le_abs_self Y])
  rw [← zeroGenerator_eq_T_sq] at ha
  rw [← oneGenerator_eq_S_T_sq_S_inv] at hb
  constructor
  · rw [hl.increment_at zeroGenerator_mem_gammaTwo x p, ← ha]
    obtain ⟨T,ht,he,hs⟩ := turn_log (γ := positiveZeroCircle (lambdaPunctured p) h₀)
      (d := true) h₀ (fun _ => rfl) b
    exact (hl.monodromy _ _ T ht he).trans hs
  · rw [hl.increment_at oneGenerator_mem_gammaTwo x (ModularGroup.S • p), ← hb]
    let y := lambdaPunctured (ModularGroup.S • p)
    have hy' : ‖1 - (y:ℂ)‖ < 1 := h₁
    have heq (t : unitInterval) :
        coord false (positiveOneCircle y hy' t) = coord false y * positiveTurn t := by
      change 1 - (positiveOneCircle y hy' t:ℂ) = (1 - (y:ℂ)) * _
      rw [positiveOneCircle_coe y hy' t]
      ring
    obtain ⟨T,ht,he,hs⟩ := turn_log (γ := positiveOneCircle y hy') (d := false) h₁ heq b
    exact (hl.monodromy _ _ T ht he).trans hs

end Goldberg.Outer
