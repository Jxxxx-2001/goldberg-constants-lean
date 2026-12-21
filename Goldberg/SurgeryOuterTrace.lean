import Goldberg.SurgeryOuterInner
import Goldberg.SurgeryTraceData

/-! Construct the overlap trace space from two coefficient families scaled
at opposite rims. Only a single endomorphism needs to be constructed within
the coefficient algebra. Both pointwise extension operators are derived. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Filter Metric Set
open scoped Topology ComplexConjugate

def laurentValue (c : ℂ) (ρ r : ℝ) (a b : ℕ → ℂ) (w : ℂ) : ℂ :=
  positiveSeries b ((w-c)/r) + negativeSeries a (ρ/(w-c))

theorem inner_sub_outer (c : ℂ) (ρ r : ℝ) (a b : ℕ → ℂ) (w : ℂ) :
    innerSeries c ρ r a b w - outerSeries c ρ a w = laurentValue c ρ r a b w := by
  unfold innerSeries outerSeries laurentValue
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℂ} {ρ r : ℝ}

structure LaurentCoordinates (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (ρ r : ℝ) where
  neg : ℕ → E →L[ℝ] ℂ
  pos : ℕ → E →L[ℝ] ℂ
  neg_sum : ∀ v, Summable (fun n => ‖neg n v‖)
  neg_bound : ∀ v, (∑' n, ‖neg n v‖) ≤ ‖v‖
  pos_sum : ∀ v, Summable (fun n => ‖pos n v‖)
  pos_bound : ∀ v, (∑' n, ‖pos n v‖) ≤ ‖v‖
  e : ℂ → E →L[ℝ] ℂ
  read : ∀ w ∈ overlap c ρ r, ∀ v, e w v =
    laurentValue c ρ r (fun n => neg n v) (fun n => pos n v) w
  sep : ∀ u v, (∀ w ∈ overlap c ρ r, e w u = e w v) → u = v
  z : E
  coord : ∀ w ∈ overlap c ρ r, e w z = w
  B : ℂ → E
  field : ∀ β w, w ∈ overlap c ρ r → e w (B β) = fieldB β w
  O : E →L[ℝ] E
  readO : ∀ w ∈ overlap c ρ r, ∀ v, e w (O v) = outerSeries c ρ (fun n => neg n v) w
  pole : ∀ A : ℂ, ∃ u : E, (∀ w ∈ overlap c ρ r, e w u = A / (w-c)) ∧
    (fun n => neg n u) = poleMode A ρ

namespace LaurentCoordinates

variable (L : LaurentCoordinates E c ρ r)
variable (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)

def toTraceSpace : TraceSpace E c ρ r := by
  let insideSpec := exists_inside hp hρ hr L.neg_sum L.neg_bound L.pos_sum L.pos_bound
  let outsideSpec := exists_outside hp (by linarith : ‖c‖ + ρ < 1) L.neg_sum L.neg_bound
  refine {
    e := L.e
    sep := L.sep
    z := L.z
    coord := L.coord
    B := L.B
    field := L.field
    I := L.O + ContinuousLinearMap.id ℝ E
    O := L.O
    jump := by simp
    inside := insideSpec.choose
    outside := outsideSpec.choose
    readI := ?_
    readO := ?_
    bound := insideSpec.choose_spec.2.1
    holo := insideSpec.choose_spec.2.2
    coeff := L.neg
    summable := L.neg_sum
    coeff_le := L.neg_bound
    series := outsideSpec.choose_spec
    pole := L.pole }
  · intro w hw v
    change L.e w (L.O v + v) = _
    rw [map_add,L.readO w hw,L.read w hw,insideSpec.choose_spec.1 w hw.2,← inner_sub_outer]
    ring
  intro w hw v
  have h := closure_collar (subset_closure hw.1)
  rw [L.readO w hw,outsideSpec.choose_spec w h.1 h.2]

theorem eval_eq : (L.toTraceSpace hp hρ hr).e = L.e := rfl
theorem coord_eq : (L.toTraceSpace hp hρ hr).z = L.z := rfl
theorem coeff_eq : (L.toTraceSpace hp hρ hr).coeff = L.neg := rfl

end LaurentCoordinates
end Goldberg.Surgery
