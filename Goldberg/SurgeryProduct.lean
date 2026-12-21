import Goldberg.SurgeryMonomial
import Goldberg.SurgeryL1

/-! Contractive Laurent multiplication in the weighted coefficient space. -/
noncomputable section
namespace Goldberg.Surgery

/-- The number of pairs of opposite powers cancelled by multiplication. -/
def cancelled (i j : ℤ) : ℕ := i.toNat + j.toNat - (i+j).toNat

theorem cancelled_eq (i j : ℤ) :
    cancelled i j = min i.toNat (-j).toNat + min (-i).toNat j.toNat := by
  unfold cancelled
  omega

theorem split_mode (c : ℂ) (ρ r : ℝ) (w : ℂ) (i : ℤ) :
    mode c ρ r w i = ((w-c)/r)^i.toNat * ((ρ:ℂ)/(w-c))^(-i).toNat := by
  by_cases hi : 0 ≤ i
  · have h : (-i).toNat = 0 := by omega
    rw [h,pow_zero,mul_one,← mode_nat,Int.toNat_of_nonneg hi]
  · have h : i.toNat = 0 := by omega
    rw [h,pow_zero,one_mul,← mode_neg,Int.toNat_of_nonneg (by omega : 0 ≤ -i),neg_neg]

/-- Multiplication of normalized monomials costs a factor ρ/r for every
cancelled pair of powers. -/
theorem mode_mul {c w : ℂ} (ρ r : ℝ) (hw : w-c ≠ 0) (i j : ℤ) :
    ((ρ:ℂ)/r)^cancelled i j * mode c ρ r w (i+j) =
      mode c ρ r w i * mode c ρ r w j := by
  have h : ((w-c)/r) * ((ρ:ℂ)/(w-c)) = (ρ:ℂ)/r := by
    rw [div_mul_div_comm,mul_comm _ (w-c),mul_div_mul_left _ _ hw]
  have h₁ : i.toNat + j.toNat = cancelled i j + (i+j).toNat := by unfold cancelled; omega
  have h₂ : (-i).toNat + (-j).toNat = cancelled i j + (-(i+j)).toNat := by unfold cancelled; omega
  rw [split_mode,split_mode,split_mode,← h,mul_pow,mul_mul_mul_comm (a := ((w-c)/r)^i.toNat),
    ← pow_add,← pow_add,h₁,h₂,pow_add,pow_add]
  ring

variable {c w : ℂ} {ρ r : ℝ}

def productVector (ρ r : ℝ) (i j : ℤ) : Seq1 :=
  ((ρ:ℂ)/r)^cancelled i j • basis1 (i+j)

theorem productVector_norm (hp : 0 < ρ) (hρ : ρ < r) (i j : ℤ) :
    ‖productVector ρ r i j‖ ≤ 1 := by
  have hr := hp.trans hρ
  rw [productVector,norm_smul,norm_basis1,mul_one,norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
    Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact (div_le_one hr).mpr hρ.le

def multiplyMode (hp : 0 < ρ) (hρ : ρ < r) (i : ℤ) : Seq1 →L[ℂ] Seq1 :=
  lift₁ (productVector ρ r i) 1 zero_le_one (productVector_norm hp hρ i)

theorem multiplyMode_norm (hp : 0 < ρ) (hρ : ρ < r) (i : ℤ) :
    ‖multiplyMode hp hρ i‖ ≤ 1 :=
  norm_lift₁_le _ _ _ _

/-- Laurent multiplication obtained by extending the bounded family of
products first in the second index and then in the first. -/
def M (hp : 0 < ρ) (hρ : ρ < r) : Seq1 →L[ℂ] Seq1 →L[ℂ] Seq1 :=
  lift₁ (multiplyMode hp hρ) 1 zero_le_one (multiplyMode_norm hp hρ)

theorem M_norm (hp : 0 < ρ) (hρ : ρ < r) : ‖M hp hρ‖ ≤ 1 :=
  norm_lift₁_le _ _ _ _

theorem M_norm_apply (hp : 0 < ρ) (hρ : ρ < r) (u : Seq1) : ‖M hp hρ u‖ ≤ ‖u‖ :=
  ((M hp hρ).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (M_norm hp hρ))

theorem M_basis (hp : 0 < ρ) (hρ : ρ < r) (i j : ℤ) :
    M hp hρ (basis1 i) (basis1 j) = ((ρ:ℂ)/r)^cancelled i j • basis1 (i+j) := by
  rw [M,lift₁_basis,multiplyMode,lift₁_basis,productVector]

/-- The real linearity of an evaluation suffices. Its compatibility with
complex coefficients is only used on the individual basis elements. -/
theorem eval_ext_basis {e : Seq1 →L[ℝ] ℂ} {T : Seq1 →L[ℂ] Seq1} {a : ℂ}
    (h : ∀ (t : ℂ) (i : ℤ), e (T (t • basis1 i)) = a * e (t • basis1 i)) (x : Seq1) :
    e (T x) = a * e x := by
  have h₁ := ((hasSum_basis1 x).map T T.continuous).map e e.continuous
  have h₂ := ((hasSum_basis1 x).map e e.continuous).mul_left a
  exact h₁.unique (h₂.congr_fun (fun i => h (x i) i))

theorem M_eval (hp : 0 < ρ) (hρ : ρ < r) (hw : w ∈ overlap c ρ r)
    {e : Seq1 →L[ℝ] ℂ} (he : ∀ (a : ℂ) (i : ℤ), e (a • basis1 i) = a * mode c ρ r w i)
    (u v : Seq1) : e (M hp hρ u v) = e u * e v := by
  have hn : w-c ≠ 0 := norm_pos_iff.mp (hp.trans (overlap_norm hw).1)
  rw [mul_comm (e u)]
  refine eval_ext_basis (T := (M hp hρ).flip v) ?_ u
  intro a i
  rw [ContinuousLinearMap.flip_apply,mul_comm (e v)]
  refine eval_ext_basis (T := M hp hρ (a • basis1 i)) ?_ v
  intro b j
  rw [map_smul (M hp hρ) a,map_smul,smul_apply,M_basis,smul_smul,smul_smul,he,he,he,
    mul_assoc,mul_assoc,mode_mul ρ r hn]
  ring

theorem M_eval_complex (hp : 0 < ρ) (hρ : ρ < r) (hw : w ∈ overlap c ρ r)
    {e : Seq1 →L[ℂ] ℂ} (he : ∀ i : ℤ, e (basis1 i) = mode c ρ r w i)
    (u v : Seq1) : e (M hp hρ u v) = e u * e v := by
  refine M_eval hp hρ hw (e := e.restrictScalars ℝ) ?_ u v
  intro a i
  change e (a • basis1 i) = _
  rw [map_smul,smul_eq_mul,he]

end Goldberg.Surgery
