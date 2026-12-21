import Goldberg.CriticalSeries
import Goldberg.ModeSumReal
import Goldberg.AnnularExpEvaluation

/-! Absolutely convergent signed frequency series on the normalized circle.
Frequencies may repeat. The block formulas below pass through Fubini before
positive projection, so they do not assume a cancellation estimate. -/
noncomputable section
namespace Goldberg.Annular
open Complex Metric Filter
open scoped Topology

structure Modes (ι : Type) where
  freq : ι → ℤ
  val : ι → ℂ
  absSum : Summable (fun i ↦ ‖val i‖)

namespace Modes
variable {ι κ : Type} {t : ℝ} {u z : ℂ}

def mass (X : Modes ι) := ∑' i, ‖X.val i‖
def eval (X : Modes ι) (u : ℂ) := ∑' i, X.val i * u ^ (X.freq i)
def dproj (X : Modes ι) (t : ℝ) (z : ℂ) :=
  ∑' i, X.val i * projectedMonomialDeriv t (X.freq i) z

theorem mass_nonneg (X : Modes ι) : 0 ≤ X.mass := tsum_nonneg (fun _ ↦ norm_nonneg _)

theorem summable_eval (X : Modes ι) (hu : ‖u‖ = 1) :
    Summable (fun i ↦ X.val i * u ^ (X.freq i)) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_zpow, hu, one_zpow, mul_one] using X.absSum

theorem summable_dproj (X : Modes ι) (ht : 0 < t) (hz : ‖z‖ < t/2) :
    Summable (fun i ↦ X.val i * projectedMonomialDeriv t (X.freq i) z) := by
  apply Summable.of_norm_bounded (X.absSum.mul_right (1/t))
  intro i
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_projectedMonomialDeriv_le ht hz.le (X.freq i)).trans
  apply div_le_div_of_nonneg_right _ ht.le
  apply projectionWeight_le_one (by positivity)
  field_simp; rfl

def pair (X : Modes ι) (Y : Modes κ) : Modes (ι ⊕ κ) where
  freq := Sum.elim X.freq Y.freq
  val := Sum.elim X.val Y.val
  absSum := Summable.sum _ X.absSum Y.absSum

theorem eval_pair (X : Modes ι) (Y : Modes κ) (hu : ‖u‖ = 1) :
    (X.pair Y).eval u = X.eval u + Y.eval u := by
  unfold eval
  apply Summable.tsum_sum
  · exact X.summable_eval hu
  · exact Y.summable_eval hu

theorem dproj_pair (X : Modes ι) (Y : Modes κ) (ht : 0 < t) (hz : ‖z‖ < t/2) :
    (X.pair Y).dproj t z = X.dproj t z + Y.dproj t z := by
  unfold dproj
  apply Summable.tsum_sum
  · exact X.summable_dproj ht hz
  · exact Y.summable_dproj ht hz

def blocks (X : ι → Modes κ) (h : Summable (fun i ↦ (X i).mass)) : Modes (ι × κ) where
  freq i := (X i.1).freq i.2
  val i := (X i.1).val i.2
  absSum := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun i ↦ (X i).absSum,h⟩

theorem eval_blocks (X : ι → Modes κ) (h : Summable (fun i ↦ (X i).mass)) (hu : ‖u‖ = 1) :
    (blocks X h).eval u = ∑' i, (X i).eval u :=
  ((blocks X h).summable_eval hu).tsum_prod

theorem dproj_blocks (X : ι → Modes κ) (h : Summable (fun i ↦ (X i).mass))
    (ht : 0 < t) (hz : ‖z‖ < t/2) :
    (blocks X h).dproj t z = ∑' i, (X i).dproj t z :=
  ((blocks X h).summable_dproj ht hz).tsum_prod

def scale (b : ℂ) (X : Modes ι) : Modes ι where
  freq := X.freq
  val i := b * X.val i
  absSum := by simpa only [norm_mul] using X.absSum.mul_left ‖b‖

theorem eval_scale (X : Modes ι) (b u : ℂ) :
    (X.scale b).eval u = b * X.eval u := by
  simp only [scale,eval,mul_assoc,← tsum_mul_left]

theorem dproj_scale (X : Modes ι) (b : ℂ) (t : ℝ) (z : ℂ) :
    (X.scale b).dproj t z = b * X.dproj t z := by
  simp only [scale,dproj,mul_assoc,← tsum_mul_left]

def constant (c : ℂ) : Modes Unit where
  freq _ := 0
  val _ := c
  absSum := (hasSum_fintype _).summable

@[simp] theorem eval_constant (c u : ℂ) : (constant c).eval u = c := by
  simp [constant,eval]
@[simp] theorem dproj_constant (c z : ℂ) (t : ℝ) : (constant c).dproj t z = 0 := by
  simp [constant,dproj,projectedMonomialDeriv]

/-- This equality uses the actual denominator polynomial and full-disk
factorization of the competitor. It is not an assumed projection formula. -/
theorem dproj_eq_deriv [Countable ι] (X : Modes ι)
    {n : ℕ} {x : Fin n → ℂ} {f g H : ℂ → ℂ}
    (hf : Critical.Factored f g x) (hx : ∀ i, ‖x i‖ < t)
    (ht : t < 1) (hz : ‖z‖ < t) (hg : AnalyticOnNhd ℂ g (closedBall 0 t))
    (hH : AnalyticOnNhd ℂ H (sphere 0 t))
    (he : ∀ w ∈ sphere (0 : ℂ) t, f =ᶠ[𝓝 w] fun v ↦ v^n * exp (H v))
    (hs : ∀ w ∈ sphere (0 : ℂ) t, H w = X.eval (w / (t : ℂ))) :
    X.dproj t z = deriv g z :=
  (hf.hasSum_deriv_of_outer hx ht hz hg hH he X.freq X.val X.absSum hs).tsum_eq

end Modes
end Goldberg.Annular
