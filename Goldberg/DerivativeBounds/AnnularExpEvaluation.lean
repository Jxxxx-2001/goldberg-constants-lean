import Goldberg.DerivativeBounds.AnnularFormalExp
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open PowerSeries
open scoped BigOperators

namespace Goldberg.Annular

private theorem coeff_mul_eval (A B : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    coeff n (A * B) * z ^ n = ∑ p ∈ Finset.antidiagonal n,
      (coeff p.1 A * z ^ p.1) * (coeff p.2 B * z ^ p.2) := by
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

private theorem hasSum_coeff_pow_eval {A : PowerSeries ℂ} {z s : ℂ}
    (hA : Summable (fun n ↦ ‖coeff n A * z ^ n‖))
    (hs : HasSum (fun n ↦ coeff n A * z ^ n) s) (k : ℕ) :
    Summable (fun n ↦ ‖coeff n (A ^ k) * z ^ n‖) ∧
    HasSum (fun n ↦ coeff n (A ^ k) * z ^ n) (s ^ k) := by
  induction k with
  | zero =>
    have h (n : ℕ) : coeff n (A ^ 0) * z ^ n = if n = 0 then 1 else 0 := by
      by_cases hn : n = 0 <;> simp [hn, coeff_one]
    simp_rw [h]
    constructor
    · have hn (n : ℕ) : ‖if n = 0 then (1 : ℂ) else 0‖ = if n = 0 then (1 : ℝ) else 0 := by
        split <;> simp
      simp_rw [hn]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    · simpa using (hasSum_ite_eq 0 (1 : ℂ))
  | succ k ih =>
    simp_rw [pow_succ, coeff_mul_eval]
    have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm ih.1 hA
    refine ⟨hnorm, ?_⟩
    convert hnorm.of_norm.hasSum using 1
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 hA,
      ih.2.tsum_eq, hs.tsum_eq]

private theorem coeff_formalExp_as_tsum {R : Type*} [NormedField R] [Algebra ℚ R]
    {A : PowerSeries R} (hA : constantCoeff A = 0) (n : ℕ) :
    coeff n (PowerSeries.subst A (PowerSeries.exp R)) =
      ∑' k, coeff n (A ^ k) / (k.factorial : R) := by
  rw [coeff_formalExp hA, tsum_eq_sum (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [map_div₀, map_one, map_natCast]
    ring
  · intro k hk
    have h : n < k := by
      rw [Finset.mem_range, not_lt] at hk
      omega
    rw [coeff_pow_eq_zero_of_lt hA h, zero_div]

private theorem summable_column_one (u : ℕ → ℕ → ℂ)
    (h : Summable (fun i : ℕ × ℕ ↦ ‖u i.1 i.2‖)) : Summable (fun n ↦ ‖u n 1‖) := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n, (1 : ℕ))) :=
    fun n m e ↦ congrArg Prod.fst e
  simpa only [Function.comp_def] using h.comp_injective hinj

/-- Evaluating the formal exponential substitution on the closed unit disk
commutes with the complex exponential under the geometric majorant. -/
theorem hasSum_coeff_formalExp_eval {A : PowerSeries ℂ} {z s : ℂ} {x y : ℝ}
    (hA₀ : constantCoeff A = 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy₁ : y < 1)
    (hz : ‖z‖ ≤ 1) (hAB : ∀ n, ‖coeff n A‖ ≤ coeff n (geometricLiftMajorant x y))
    (hA : HasSum (fun n ↦ coeff n A * z ^ n) s) :
    HasSum (fun n ↦ coeff n (PowerSeries.subst A (PowerSeries.exp ℂ)) * z ^ n)
      (Complex.exp s) := by
  let B := geometricLiftMajorant x y
  let term (n k : ℕ) := coeff n (A ^ k) / (k.factorial : ℂ) * z ^ n
  let mass (n k : ℕ) := coeff n (B ^ k) / (k.factorial : ℝ)
  have hB₀ : constantCoeff B = 0 := constantCoeff_geometricLiftMajorant x y
  have hmass₀ (n k : ℕ) : 0 ≤ mass n k :=
    div_nonneg ((norm_nonneg _).trans (norm_coeff_pow_le hAB k n)) (by positivity)
  have hm (n : ℕ) : (∑' k, mass n k) = geometricExpCoeff x y n :=
    (coeff_formalExp_as_tsum hB₀ n).symm.trans (coeff_formalExp_geometricLiftMajorant x y n)
  have hmf (n : ℕ) : Function.HasFiniteSupport (mass n) := by
    apply (Finset.finite_toSet (Finset.range (n + 1))).subset
    intro k hk
    by_contra hnot
    have h : n < k := by
      change k ∉ Finset.range (n + 1) at hnot
      rw [Finset.mem_range, not_lt] at hnot
      omega
    exact hk (by simp [mass, coeff_pow_eq_zero_of_lt hB₀ h])
  have hmajor : Summable (Function.uncurry mass) :=
    (summable_prod_of_nonneg (fun i ↦ hmass₀ i.1 i.2)).mpr
      ⟨fun n ↦ summable_of_hasFiniteSupport (hmf n), by
        simpa only [hm] using (hasSum_geometricExpCoeff hx hy hy₁).summable⟩
  have hterm (n k : ℕ) : ‖term n k‖ ≤ mass n k := by
    simp only [term, mass, norm_mul, norm_pow, norm_div, Complex.norm_natCast]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
    exact div_le_div_of_nonneg_right (norm_coeff_pow_le hAB k n) (by positivity)
  have hterms : Summable (Function.uncurry term) :=
    (Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
      (fun i : ℕ × ℕ ↦ hterm i.1 i.2) hmajor).of_norm
  have hrow (n : ℕ) :
      (∑' k, term n k) = coeff n (PowerSeries.subst A (PowerSeries.exp ℂ)) * z ^ n := by
    have hkfinite : Function.HasFiniteSupport (fun k ↦ coeff n (A ^ k) / (k.factorial : ℂ)) := by
      apply (Finset.finite_toSet (Finset.range (n + 1))).subset
      intro k hk
      by_contra hnot
      have hlt : n < k := by
        change k ∉ Finset.range (n + 1) at hnot
        rw [Finset.mem_range, not_lt] at hnot
        omega
      exact hk (by simp [coeff_pow_eq_zero_of_lt hA₀ hlt])
    rw [coeff_formalExp_as_tsum hA₀, ← (summable_of_hasFiniteSupport hkfinite).tsum_mul_right]
  have hAnorm : Summable (fun n ↦ ‖coeff n A * z ^ n‖) := by
    have hnorm : Summable (fun i : ℕ × ℕ ↦ ‖term i.1 i.2‖) :=
      Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
        (fun i : ℕ × ℕ ↦ hterm i.1 i.2) hmajor
    have hh := summable_column_one term hnorm
    simpa only [term, pow_one, Nat.factorial_one, Nat.cast_one, div_one] using hh
  have hcol (k : ℕ) : (∑' n, term n k) = s ^ k / (k.factorial : ℂ) := by
    have hp := (hasSum_coeff_pow_eval hAnorm hA k).2
    have h := hp.div_const (k.factorial : ℂ)
    convert h.tsum_eq using 1
    apply tsum_congr
    intro n
    simp only [term]
    ring
  have hsrows : Summable (fun n ↦ ∑' k, term n k) := hterms.prod
  have hsum := hsrows.hasSum
  simp_rw [hrow] at hsum
  convert hsum using 1
  calc
    Complex.exp s = ∑' k : ℕ, s ^ k / (k.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp s).tsum_eq.symm
    _ = ∑' k, ∑' n, term n k := tsum_congr fun k ↦ (hcol k).symm
    _ = ∑' n, ∑' k, term n k := hterms.tsum_comm
    _ = _ := tsum_congr hrow

end Goldberg.Annular
