import Goldberg.SurgeryL1
import Goldberg.SurgeryMonomial
import Goldberg.SurgeryOuterAssembly

/-! Evaluation of normalized Laurent sequences. The positive and
negative series coincide with a single absolutely convergent sum on
the overlap. Every such evaluation is complex linear and contractive. -/
noncomputable section
namespace Goldberg.Surgery

def seqRead (c : ℂ) (ρ r : ℝ) (w : ℂ) (x : Seq1) : ℂ :=
  laurentRead c ρ r neg1 pos1 w x

variable {c w : ℂ} {ρ r : ℝ} {x : Seq1}

theorem seqRead_eq_tsum
    (hs : Summable (fun i : ℤ => x i * mode c ρ r w i)) :
    seqRead c ρ r w x = ∑' i : ℤ, x i * mode c ρ r w i := by
  have hp := hs.comp_injective (Nat.cast_injective (R := ℤ))
  have hn := hs.comp_injective @Int.negSucc.inj
  rw [tsum_of_nat_of_neg_add_one (f := fun i : ℤ => x i * mode c ρ r w i) hp hn]
  simp only [seqRead,laurentRead,laurentValue,negativeSeries,positiveSeries,
    mode_nat,mode_neg_succ,neg1_apply,pos1_apply]

theorem seqRead_basis (c : ℂ) (ρ r : ℝ) (w a : ℂ) (i : ℤ) :
    seqRead c ρ r w (a • basis1 i) = a * mode c ρ r w i := by
  have he (j : ℤ) (hj : j ≠ i) : (a • basis1 i) j * mode c ρ r w j = 0 := by
    simp [lp.coeFn_smul,basis1_apply,hj]
  have hs : Summable (fun j : ℤ => (a • basis1 i) j * mode c ρ r w j) := by
    apply summable_of_ne_finset_zero (s := {i})
    intro j hj
    exact he j (by simpa using hj)
  rw [seqRead_eq_tsum hs,tsum_eq_single i he]
  simp [lp.coeFn_smul,basis1_apply]

theorem seqRead_basis1 (c : ℂ) (ρ r : ℝ) (w : ℂ) (i : ℤ) :
    seqRead c ρ r w (basis1 i) = mode c ρ r w i := by
  simpa only [one_smul,one_mul] using seqRead_basis c ρ r w 1 i

theorem seqRead_hasSum (hp : 0 < ρ) (hw : w ∈ overlap c ρ r) (x : Seq1) :
    HasSum (fun i : ℤ => x i * mode c ρ r w i) (seqRead c ρ r w x) := by
  have hs : Summable (fun i : ℤ => x i * mode c ρ r w i) :=
    summable_lift₁ _ 1 (mode_norm hp hw) x
  rw [seqRead_eq_tsum hs]
  exact hs.hasSum

open scoped Classical in
def seqEval (c : ℂ) (ρ r : ℝ) (hp : 0 < ρ) (w : ℂ) : Seq1 →L[ℂ] ℂ :=
  if hw : w ∈ overlap c ρ r then lift₁ _ 1 zero_le_one (mode_norm hp hw) else 0

theorem seqEval_apply (hp : 0 < ρ) (hw : w ∈ overlap c ρ r) (x : Seq1) :
    seqEval c ρ r hp w x = seqRead c ρ r w x := by
  rw [seqEval,dite_eq_left hw,lift₁_apply]
  exact (seqRead_hasSum hp hw x).tsum_eq

theorem seqEval_norm (hp : 0 < ρ) (w : ℂ) : ‖seqEval c ρ r hp w‖ ≤ 1 := by
  unfold seqEval
  split
  · exact norm_lift₁_le _ _ _ _
  · simp

theorem seqRead_norm (hp : 0 < ρ) (hw : w ∈ overlap c ρ r) (x : Seq1) :
    ‖seqRead c ρ r w x‖ ≤ ‖x‖ := by
  rw [← seqEval_apply hp hw]
  exact ((seqEval c ρ r hp w).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (seqEval_norm hp w))

theorem seqRead_smul (hp : 0 < ρ) (hw : w ∈ overlap c ρ r) (a : ℂ) (x : Seq1) :
    seqRead c ρ r w (a • x) = a * seqRead c ρ r w x := by
  rw [← seqEval_apply hp hw,← seqEval_apply hp hw,map_smul,smul_eq_mul]

theorem seqRead_eval_complex (hp : 0 < ρ) :
    ∃ e : ℂ → Seq1 →L[ℂ] ℂ, ∀ w ∈ overlap c ρ r, ∀ x, e w x = seqRead c ρ r w x :=
  ⟨seqEval c ρ r hp,fun _ hw => seqEval_apply hp hw⟩

theorem seqRead_eval (hp : 0 < ρ) :
    ∃ e : ℂ → Seq1 →L[ℝ] ℂ, ∀ w ∈ overlap c ρ r, ∀ x, e w x = seqRead c ρ r w x :=
  ⟨fun w => (seqEval c ρ r hp w).restrictScalars ℝ,fun _ hw => seqEval_apply hp hw⟩

end Goldberg.Surgery
