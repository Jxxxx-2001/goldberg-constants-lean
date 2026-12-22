import Goldberg.Monodromy.OuterLiftCyclic

/-! The precise monodromies required by the annular model bounds. -/
noncomputable section
namespace Goldberg.Outer
open Words UpperHalfPlane Set Matrix.ProjectiveSpecialLinearGroup
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus
open scoped MatrixGroups
set_option maxHeartbeats 900000

variable {f : ℂ → ℂ} {A B : Multiset ℂ}

theorem lift_profile (hd : Data f A B) {m n : ℕ} (ha : A.card = m)
    (hb : B.card = n) (hr : radius f ≤ 0.0255) (hn : 0 < n) (hm : n < m)
    (u : Runs) (he : ∀ w ∈ fiveWords,
      runSums (runs true w) = ((m:ℤ),(n:ℤ)) → runs true w = u) :
    Realizes (exterior hd.holo hr) u := by
  obtain ⟨w,hw,h,hs⟩ := five_lifts hd (by omega) (by omega) hr
  rw [ha,hb] at hs
  rwa [← he w hw hs]

theorem lift21 {a b s : ℂ} (hf : Triple f a b s) (hr : radius f ≤ 0.0255) :
    Realizes (exterior (Data.holo hf) hr) [⟨true,2⟩,⟨false,1⟩] := by
  exact lift_profile hf (m:=2) (n:=1) (by simp) (by simp) hr (by decide) (by decide) _ (by decide)

theorem lift31 (hd : Data f A B) (ha : A.card = 3) (hb : B.card = 1) (hr : radius f ≤ 0.0255) :
    Realizes (exterior hd.holo hr) [⟨true,3⟩,⟨false,1⟩] :=
  lift_profile hd ha hb hr (by decide) (by decide) _ (by decide)

def flip32 : SL(2,ℤ) := zeroGenerator * (ModularGroup.S * (ModularGroup.T * ModularGroup.S))

theorem flip32_value (x : ℍ) : lambdaRatio (flip32 • x) = 1 / lambdaRatio x := by
  have he (p : ℍ) : lambdaRatio (zeroGenerator • p) = lambdaRatio p := by
    let d : Deck := ⟨sl2zToPSL2R zeroGenerator,_,zeroGenerator_mem_gammaTwo,rfl⟩
    have h := lambdaPunctured_quotientCovering.map_smul d (e := p)
    rw [Subgroup.smul_def,show d.val = sl2zToPSL2R zeroGenerator from rfl,
      sl2zToPSL2R_smul] at h
    exact congrArg Subtype.val h
  rw [flip32,mul_smul,he,mul_smul,mul_smul,lambdaRatio_S,lambdaRatio_T,lambdaRatio_S,
    show 1 - lambdaRatio x - 1 = -lambdaRatio x by ring,div_neg]
  have hx := lambdaRatio_ne_zero x
  field_simp
  ring

theorem flip32_matrix :
    flip32 * wordSL [⟨true,2⟩,⟨false,1⟩,⟨true,1⟩,⟨false,1⟩] =
      -(wordSL [⟨false,-1⟩,⟨true,-3⟩] * flip32) := by
  apply entries_eq
  decide

theorem Exterior.inv (hf : Exterior f) : Exterior (fun z => 1 / f z) := by
  have hz (z : ℂ) (h : z ∈ ann) : f z ≠ 0 := fun e => hf.maps h (Or.inl e)
  refine ⟨fun z h => (differentiableWithinAt_const (1:ℂ)).div (hf.holo z h) (hz z h),?_⟩
  intro z h he
  change 1 / f z = 0 ∨ 1 / f z = 1 at he
  rcases he with he|he
  · exact div_ne_zero one_ne_zero (hz z h) he
  · exact hf.maps h (Or.inr ((div_eq_iff (hz z h)).mp he |>.trans (one_mul _) |>.symm))

theorem lift32 (hd : Data f A B) (ha : A.card = 3) (hb : B.card = 2) (hr : radius f ≤ 0.0255) :
    ∃ hf : Exterior (fun z => 1 / f z), Realizes hf [⟨false,-1⟩,⟨true,-3⟩] := by
  obtain ⟨H,hH,he⟩ := lift_profile hd ha hb hr (by decide) (by decide)
    [⟨true,2⟩,⟨false,1⟩,⟨true,1⟩,⟨false,1⟩] (by decide)
  let G : C(strip,ℍ) := ⟨fun z => flip32 • H z,
    (continuous_const_smul (flip32 : GL (Fin 2) ℝ)).comp H.continuous⟩
  refine ⟨(exterior hd.holo hr).inv,G,?_,?_⟩
  · funext z
    apply Subtype.ext
    change lambdaRatio (flip32 • H z) = 1 / f (Complex.exp z)
    rw [flip32_value,show lambdaRatio (H z) = f (Complex.exp z) from
      congrArg Subtype.val (congrFun hH z)]
  · intro z
    change flip32 • H (shift z) = _ • (flip32 • H z)
    rw [he,← mul_smul,flip32_matrix,ModularGroup.SL_neg_smul,mul_smul]

end Goldberg.Outer
