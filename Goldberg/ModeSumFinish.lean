import Goldberg.ModeSumThrough
import Goldberg.ModeSumCompose
import Goldberg.OuterLiftProfiles

/-! Realizing B⁻¹ A⁻ᵖ for 1/f gives the inverse covering for f, with
the same normalization of the fixed annulus and the same modular functions. -/
noncomputable section
namespace Goldberg.Annular
open Outer Words UpperHalfPlane Set
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups
variable {p : ℕ} {f : ℂ → ℂ}

def reversedRuns (p : ℕ) : Runs := [⟨false,-1⟩,⟨true,-(p:ℤ)⟩]
def reversedBand (p : ℕ) (z : ℂ) : ℂ := Complex.log (innerRadius (K p):ℂ) - toBand p z

theorem reverse_exp (p : ℕ) (z : ℂ) :
    Complex.exp (reversedBand p z) = (innerRadius (K p):ℂ) / Complex.exp (toBand p z) := by
  have hj : 0 < innerRadius (K p) := Real.exp_pos _
  rw [reversedBand,Complex.exp_sub,Complex.exp_log (Complex.ofReal_ne_zero.mpr hj.ne')]

theorem reverse_band_mem (hp : 1 < p) {z : ℂ} (hz : 0 < z.im) :
    reversedBand p z ∈ band (innerRadius (K p)) := by
  change ‖Complex.exp (reversedBand p z)‖ ∈ Ioo (innerRadius (K p)) 1
  rw [reverse_exp]
  exact inv_mem (Real.exp_pos _) (toBand_mem hp hz)

theorem reverse_band_shift (hp : 1 < p) (w : ℍ) :
    reversedBand p ((wordSL (reversedRuns p) • w : ℍ):ℂ) = reversedBand p w + period := by
  have he : wordSL (reversedRuns p) = (standardSL p)⁻¹ := by
    simp [standardSL,standardRuns,reversedRuns,wordSL,zpow_neg]
  have h := toBand_shift hp ((standardSL p)⁻¹ • w)
  rw [smul_inv_smul] at h
  rw [he,reversedBand,reversedBand,h]
  abel

theorem reverse_cover_band (hp : 1 < p) (w : ℍ) :
    reverseCover (innerRadius (K p)) (cover p) (Complex.exp (reversedBand p w)) =
      1 / lambdaRatio w := by
  have hj : 0 < innerRadius (K p) := Real.exp_pos _
  rw [reverseCover,reverse_exp,div_div_eq_mul_div,mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr hj.ne'),cover_band hp]

theorem through_reversed (hp : 1 < p) {hf : Exterior (fun z => 1 / f z)}
    (hs : Realizes hf (reversedRuns p)) :
    Through f (reverseCover (innerRadius (K p)) (cover p)) (innerRadius (K p)) := by
  obtain ⟨G,hG,he⟩ := hs
  have hm (z : ℂ) (hz : z ∈ strip) : 0 < (complexLift G z).im := by
    rw [complexLift_apply G ⟨z,hz⟩]
    exact (G _).im_pos
  apply through_of_strip (F := fun z => reversedBand p (complexLift G z))
  · intro z hz
    exact ((toBand_holo hp (hm z hz)).comp z (hf.holomorphic hG z hz)).const_sub _
  · exact fun z hz => reverse_band_mem hp (hm z hz)
  · intro z hz
    change reversedBand p (complexLift G (shift ⟨z,hz⟩)) = _
    rw [complexLift_apply,he,complexLift_apply G ⟨z,hz⟩]
    exact reverse_band_shift hp _
  · intro z hz
    rw [complexLift_apply G ⟨z,hz⟩,reverse_cover_band hp]
    have h : lambdaRatio (G ⟨z,hz⟩) = 1 / f (Complex.exp z) :=
      congrArg Subtype.val (congrFun hG ⟨z,hz⟩)
    rw [h,one_div_one_div]

theorem K_two : K 2 = 3 := by norm_num [K]
theorem K_three : K 3 = 5 := by norm_num [K]

theorem split_lifts : SplitLifts (cover 2) := by
  intro f a b s ht _ hr
  rw [← K_two]
  exact through_standard (by decide) (lift21 ht hr)

theorem three_lifts : ThreeLifts (cover 3) := by
  intro f A B hd ha _ _ hr
  rw [← K_three]
  refine ⟨fun hb => through_standard (by decide) (lift31 hd ha hb hr),?_⟩
  intro hb
  obtain ⟨hf,hs⟩ := lift32 hd ha hb hr
  exact through_reversed (by decide) hs

variable {L M : C(ℍ,ℂ)}

theorem bounds_split (hL : LambdaLog true L)
    (hy : Envelope (Y 2 L) (innerRadius 3) 0.7 59 15 19 15 19) : BoundsSplit := by
  have h := model_Y (p := 2) (by decide) hL
  rw [K_two] at h
  intro f a b s ht hab hr
  exact TwoModel.bounds_split ⟨h,hy⟩ split_lifts ht hab hr

theorem bounds_three (hL : LambdaLog true L) (hM : LambdaLog false M)
    (hy : Envelope (Y 3 L) (innerRadius 5) 0.7 66 7 29 21 34)
    (hz : Envelope (Z 3 M) (innerRadius 5) 0.7 66 10 28 6 20)
    (ht : Envelope (fun w => Z 3 M w - Y 3 L w) (innerRadius 5) 0.7 66 4 13 26 26) :
    BoundsThree := by
  have h := model_Y (p := 3) (by decide) hL
  have h' := model_Z (p := 3) (by decide) hM
  rw [K_three] at h h'
  intro f A B hd ha hb hb' hr
  exact ThreeModel.bounds_three ⟨h,h',hy,hz,ht⟩ three_lifts hd ha hb hb' hr

theorem bounds_of_modular_envelopes
    (hy₂ : ∀ L : C(ℍ,ℂ), LambdaLog true L →
      Envelope (Y 2 L) (innerRadius 3) 0.7 59 15 19 15 19)
    (hy₃ : ∀ L : C(ℍ,ℂ), LambdaLog true L →
      Envelope (Y 3 L) (innerRadius 5) 0.7 66 7 29 21 34)
    (hz : ∀ M : C(ℍ,ℂ), LambdaLog false M →
      Envelope (Z 3 M) (innerRadius 5) 0.7 66 10 28 6 20)
    (ht : ∀ L M : C(ℍ,ℂ), LambdaLog true L → LambdaLog false M →
      Envelope (fun w => Z 3 M w - Y 3 L w) (innerRadius 5) 0.7 66 4 13 26 26) :
    BoundsSplit ∧ BoundsThree := by
  obtain ⟨L,hL⟩ := lambda_log_exists true
  obtain ⟨M,hM⟩ := lambda_log_exists false
  exact ⟨bounds_split hL (hy₂ L hL),bounds_three hL hM (hy₃ L hL) (hz M hM) (ht L M hL hM)⟩

end Goldberg.Annular
