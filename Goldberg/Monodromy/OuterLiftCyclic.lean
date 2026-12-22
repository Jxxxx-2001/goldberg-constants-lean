import Goldberg.Monodromy.OuterLiftRealized
import Goldberg.Definitions.Main

/-! Cyclic normalization acts on actual lifts by deck transformations. -/
noncomputable section
namespace Goldberg.Outer
open Words UpperHalfPlane Set Matrix.ProjectiveSpecialLinearGroup
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
set_option maxHeartbeats 700000

variable {f : ℂ → ℂ} {hf : Exterior f} {u v : Runs}

theorem wordSL_append (u v : Runs) : wordSL (u ++ v) = wordSL u * wordSL v := by
  induction u with
  | nil => simp [wordSL]
  | cons r u ih => simp [wordSL,ih,mul_assoc]

theorem wordSL_free (h : FreeEq u v) : wordSL u = wordSL v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons _ _ ih => rw [wordSL,wordSL,ih]
  | zero => simp [wordSL]
  | join => simp [wordSL,zpow_add,mul_assoc]

theorem Realizes.rotate (hu : Realizes hf (u ++ v)) : Realizes hf (v ++ u) := by
  obtain ⟨H,hH,he⟩ := hu
  let d : Deck := ⟨sl2zToPSL2R (wordSL v),_, wordSL_mem v,rfl⟩
  let G : C(strip,ℍ) := ⟨fun z => d • H z,
    (lambdaPunctured_quotientCovering.continuous_const_smul d).comp H.continuous⟩
  refine ⟨G,?_,?_⟩
  · funext z
    change lambdaPunctured (d • H z) = _
    rw [lambdaPunctured_quotientCovering.map_smul]
    exact congrFun hH z
  · have hd (z : strip) : G z = wordSL v • H z := by
      change d • H z = _
      rw [Subgroup.smul_def]
      exact sl2zToPSL2R_smul _ _
    intro z
    rw [hd,hd,he,wordSL_append,wordSL_append,mul_smul,mul_smul]

theorem Realizes.cyclic (hu : Realizes hf u) (h : CyclicEq u v) : Realizes hf v := by
  induction h with
  | free h =>
    obtain ⟨H,hH,he⟩ := hu
    exact ⟨H,hH,fun z => by rw [he,wordSL_free h]⟩
  | rotate => exact hu.rotate
  | trans _ _ h₁ h₂ => exact h₂ (h₁ hu)

theorem five_lifts {A B : Multiset ℂ} (hd : Data f A B)
    (hn : 0 < B.card) (hm : B.card < A.card) (hr : radius f ≤ 0.0255) :
    ∃ w ∈ fiveWords, Realizes (exterior hd.holo hr) (runs true w) ∧
      runSums (runs true w) = ((A.card:ℤ),(B.card:ℤ)) := by
  obtain ⟨u,hu⟩ := (exterior hd.holo hr).realizes
  have hs := hu.sums hd hr
  obtain ⟨w,hw,he⟩ := classified_runs
    (show (runSums u).1 > (runSums u).2 by rw [hs]; dsimp; omega)
    (show 0 < (runSums u).2 by rw [hs]; dsimp; omega) hu.trace
  exact ⟨w,hw,hu.cyclic he,(hu.cyclic he).sums hd hr⟩

end Goldberg.Outer
