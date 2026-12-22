import Goldberg.Covering.Barrier
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Soundness of the two interval polynomial checks. The Horner semantics
is proved by induction for the actual list operations in Barrier.lean. -/
noncomputable section
namespace Goldberg.Barrier
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private def ev (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: v => (a:ℝ) + x * ev x v

private theorem ev_tail (x : ℝ) (v : List ℚ) : ev x (v ++ [0]) = ev x v := by
  induction v with
  | nil => simp [ev]
  | cons h v ih => simp [ev,ih]

private theorem ev_zip (x : ℝ) (u v : List ℚ) (hu : u.length = v.length)
    (a d : ℚ) :
    ev x (List.zipWith (fun p q => a*p + d*q) u v) = a * ev x u + d * ev x v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [ev]
  | cons p u ih =>
    cases v with
    | nil => simp at hu
    | cons q v =>
      simp only [List.length_cons, Nat.succ.injEq] at hu
      rw [List.zipWith_cons_cons,ev,ih v hu,ev,ev]
      push_cast
      ring

private theorem ev_lin (x : ℝ) (v : List ℚ) (a d : ℚ) :
    ev x (lin v a d) = (a + d*x) * ev x v := by
  rw [lin,ev_zip x _ _ (by simp),ev_tail,ev]
  push_cast
  ring

private theorem len_lin (v : List ℚ) (a d : ℚ) : (lin v a d).length = v.length + 1 := by
  simp [lin,List.length_zipWith]

private theorem ev_sub (x : ℝ) (u v : List ℚ) (hu : u.length = v.length)
    (m : ℚ) :
    ev x (List.zipWith (fun p q => p - m*q) u v) = ev x u - m * ev x v := by
  simpa only [one_mul,neg_mul,sub_eq_add_neg,Rat.cast_one,Rat.cast_neg] using
    ev_zip x u v hu 1 (-m)

private theorem ev_nonneg {x : ℝ} (hx : 0 ≤ x) {v : List ℚ}
    (h : v.all (fun p => decide (0 < p)) = true) : 0 ≤ ev x v := by
  induction v with
  | nil => simp [ev]
  | cons p v ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : (0:ℝ) < p := by exact_mod_cast h.1
    exact add_nonneg hp.le (mul_nonneg hx (ih h.2))

private theorem ev_pos {x : ℝ} (hx : 0 ≤ x) {v : List ℚ}
    (h : checkPoly v) : 0 < ev x v := by
  obtain ⟨hl,h⟩ := h
  cases v with
  | nil => simp at hl
  | cons p v =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : (0:ℝ) < p := by exact_mod_cast h.1
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hx (ev_nonneg hx h.2))

def rationalTerm (X : ℝ) (q : ℚ × ℚ) : ℝ := q.2 / (X + (q.1:ℝ)^2)
def boundarySum (X : ℝ) : ℝ := (terms.map (rationalTerm X)).sum

private abbrev State := List ℚ × List ℚ
private def step (a d c e : ℚ) : State → ℚ × ℚ → State :=
  fun (p,t) (h,m) =>
    let f := fun v => lin v (a+h^2*c) (d+h^2*e)
    (List.zipWith (fun x y => x-m*y) (f p) (lin t c e),f t)

private theorem ev_factor (x X : ℝ) (a d c e : ℚ)
    (hx : X * (c + e*x) = a + d*x) (h : ℚ) (v : List ℚ) :
    ev x (lin v (a+h^2*c) (d+h^2*e)) =
      (X + (h:ℝ)^2) * (c + e*x) * ev x v := by
  rw [ev_lin]
  push_cast
  rw [add_mul X, hx]
  ring

private theorem step_eq (x X : ℝ) (a d c e : ℚ)
    (hx : X * (c + e*x) = a + d*x) (hc : 0 < (c:ℝ) + e*x)
    (s : State) (q : ℚ × ℚ) (hq : 0 < X + (q.1:ℝ)^2)
    (hl : s.1.length = s.2.length) (ht : 0 < ev x s.2) :
    let u := step a d c e s q
    u.1.length = u.2.length ∧ 0 < ev x u.2 ∧
    ev x u.1 / ev x u.2 = ev x s.1 / ev x s.2 - rationalTerm X q := by
  rcases s with ⟨p,t⟩
  rcases q with ⟨h,m⟩
  dsimp only [step] at *
  refine ⟨by simp only [List.length_zipWith,len_lin,hl,min_self],?_,?_⟩
  · rw [ev_factor x X a d c e hx]
    exact mul_pos (mul_pos hq hc) ht
  · rw [ev_sub x _ _ (by rw [len_lin,len_lin,hl]),
      ev_factor x X a d c e hx,ev_factor x X a d c e hx,ev_lin,rationalTerm]
    field_simp

private theorem fold_eq (x X : ℝ) (a d c e : ℚ)
    (hx : X * (c + e*x) = a + d*x) (hc : 0 < (c:ℝ) + e*x)
    (l : List (ℚ × ℚ)) (h : ∀ q ∈ l, 0 < X + (q.1:ℝ)^2)
    (s : State) (hl : s.1.length = s.2.length) (ht : 0 < ev x s.2) :
    let u := l.foldl (step a d c e) s
    0 < ev x u.2 ∧ ev x u.1 / ev x u.2 = ev x s.1 / ev x s.2 -
      (l.map (rationalTerm X)).sum := by
  induction l generalizing s with
  | nil => simpa using ht
  | cons q l ih =>
    obtain ⟨hlen,hpos,he⟩ := step_eq x X a d c e hx hc s q
      (h q (by simp)) hl ht
    obtain ⟨hpos',he'⟩ := ih (fun w hw => h w (by simp [hw])) _ hlen hpos
    refine ⟨hpos',?_⟩
    rw [List.foldl_cons,he',he,List.map_cons,List.sum_cons]
    ring

private theorem denominators {X : ℝ} (hX : 0 ≤ X) :
    ∀ q ∈ terms, 0 < X + (q.1:ℝ)^2 := by
  have h : ∀ q ∈ terms, 0 < q.1 := by decide +kernel
  intro q hq
  have hp : (0:ℝ) < q.1 := by exact_mod_cast h q hq
  positivity

private theorem eval_chart (l : List (ℚ × ℚ)) {x X : ℝ}
    (h : ∀ q ∈ l, 0 < X + (q.1:ℝ)^2) (h0 : 0 ≤ x)
    (a d c e : ℚ) (hx : X * (c + e*x) = a + d*x) (hc : 0 < (c:ℝ) + e*x)
    (ok : checkPoly (l.foldl (step a d c e) ([1-2*b],[1])).1) :
    (l.map (rationalTerm X)).sum < 1 - 2*(b:ℝ) := by
  let t : State := ([1-2*b],[1])
  let u := l.foldl (step a d c e) t
  have hp : 0 < ev x u.1 := ev_pos h0 ok
  have ht : 0 < ev x t.2 := by simp [t,ev]
  obtain ⟨hden,he⟩ := fold_eq x X a d c e hx hc l h t rfl ht
  have hk : 0 < ev x u.1 / ev x u.2 := div_pos hp hden
  change ev x u.1 / ev x u.2 = ev x t.1 / ev x t.2 - (l.map (rationalTerm X)).sum at he
  rw [he] at hk
  simpa [t,ev] using (sub_pos.mp hk)

private theorem chart_bound {x X : ℝ} (hX : 0 ≤ X) (h0 : 0 ≤ x)
    (a d c e : ℚ) (hx : X * (c + e*x) = a + d*x) (hc : 0 < (c:ℝ) + e*x)
    (ok : checkPoly (numerator a d c e)) : boundarySum X < 1 - 2*(b:ℝ) := by
  unfold numerator at ok
  exact eval_chart terms (denominators hX) h0 a d c e hx hc ok

theorem boundarySum_lt {X : ℝ} (hX : 0 ≤ X) : boundarySum X < 1 - 2*(b:ℝ) := by
  rcases lt_or_ge X 4 with h | h
  · have hu : 0 ≤ X / (4-X) := div_nonneg hX (by linarith)
    apply chart_bound hX hu 0 4 1 1 _ _ pieces.1
    · push_cast
      have hm : 0 < 4-X := by linarith
      field_simp
      ring
    · push_cast
      linarith
  · apply chart_bound hX (sub_nonneg.mpr h) 4 1 1 0 _ _ pieces.2
    · push_cast
      ring
    · norm_num
end Goldberg.Barrier
