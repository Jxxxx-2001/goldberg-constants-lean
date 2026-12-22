import Goldberg.Variation.SurgeryModel
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The coefficient family defines an operator-valued analytic function
inside the unit disk. Operator norm bounds only need to hold mode by mode. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def evalSeries (A : ℕ → E →L[ℝ] ℂ) (w : ℂ) : E →L[ℝ] ℂ :=
  ∑' n : ℕ, w^(n+1) • A n

variable {A : ℕ → E →L[ℝ] ℂ} {w : ℂ}

private theorem evalSeries_le (hA : ∀ n, ‖A n‖ ≤ 1) {r : ℝ} (hr : r ≤ 1)
    (n : ℕ) (hw : ‖w‖ ≤ r) : ‖w^(n+1) • A n‖ ≤ r^n := by
  rw [norm_smul,norm_pow,pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (hA n)).trans
    ((mul_le_of_le_one_right (by positivity) (hw.trans hr)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw _))

theorem evalSeries_apply (hA : ∀ n, ‖A n‖ ≤ 1) (hw : ‖w‖ < 1) (x : E) :
    evalSeries A w x = negativeSeries (fun n => A n x) w := by
  have hs : Summable (fun n : ℕ => w^(n+1) • A n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw)
      (fun n => evalSeries_le hA hw.le n le_rfl)
  let L := ContinuousLinearMap.apply ℝ ℂ x
  change L (∑' n : ℕ, w^(n+1) • A n) = _
  rw [L.map_tsum hs,negativeSeries]
  apply tsum_congr
  intro n
  change w^(n+1) * (A n x) = _
  rw [mul_comm]

theorem evalSeries_analytic (hA : ∀ n, ‖A n‖ ≤ 1) (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (evalSeries A) w := by
  obtain ⟨r,hr,hr'⟩ := exists_between hw
  have hp := (norm_nonneg w).trans hr.le
  have ha : DifferentiableOn ℂ (evalSeries A) (ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n z => z^(n+1) • A n) (summable_geometric_of_lt_one hp hr')
      (by intro n; fun_prop) isOpen_ball
    intro n z hz
    exact evalSeries_le hA hr'.le n (by rw [mem_ball,dist_zero_right] at hz; exact hz.le)
  exact ha.analyticAt (isOpen_ball.mem_nhds (by rwa [mem_ball,dist_zero_right]))

def conjCoeff (A : ℕ → E →L[ℝ] ℂ) (n : ℕ) : E →L[ℝ] ℂ :=
  conjCLE.toContinuousLinearMap.comp (A n)

theorem conjCoeff_le (hA : ∀ n, ‖A n‖ ≤ 1) : ∀ n, ‖conjCoeff A n‖ ≤ 1 := by
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖conj (A n x)‖ ≤ _
  rw [norm_conj]
  exact ((A n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))

theorem analytic_exterior {O : ℂ → E →L[ℝ] ℂ} {p : ℂ} (hO : AnalyticAt ℂ O p)
    (β : ℂ) (q : E) {v : ℝ → E} (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (exterior β q O v) (0,p) := by
  have ht : AnalyticAt ℝ (fun x : ℝ × ℂ => x.1) (0,p) := analyticAt_fst
  have hz : AnalyticAt ℝ (fun x : ℝ × ℂ => x.2) (0,p) := analyticAt_snd
  have hO' : AnalyticAt ℝ O p := hO.restrictScalars
  have hpair : AnalyticAt ℝ (fun x : ℝ × ℂ => (O x.2, v x.1)) (0,p) :=
    (hO'.comp (f := fun x : ℝ × ℂ => x.2) (x := (0,p)) hz).prod
      (hv.comp (f := fun x : ℝ × ℂ => x.1) (x := (0,p)) ht)
  have he : AnalyticAt ℝ (fun x : ℝ × ℂ => O x.2 (v x.1)) (0,p) :=
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ)).analyticAt_bilinear _).comp hpair
  have hb : AnalyticAt ℝ (fun x : ℝ × ℂ => fieldB β x.2) (0,p) :=
    analyticAt_const.sub (analyticAt_const.mul (hz.pow 2))
  have hc : AnalyticAt ℝ (fun x : ℝ × ℂ => 1-(1+M₀ β q^2)*x.1^2) (0,p) :=
    analyticAt_const.sub (analyticAt_const.mul (ht.pow 2))
  exact (hc.smul hz).add ((ht.smul hb).add he)

end Goldberg.Surgery
