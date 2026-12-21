import Goldberg.OuterLiftIntegral
import Goldberg.OuterLiftExtend
import Mathlib.Data.Multiset.Sort

/-! Add the affine estimates along the sorted arguments of the divisor. Repeated
points, repeated arguments and the origin are allowed. -/
noncomputable section
namespace Goldberg.Outer
open Set Real
set_option maxHeartbeats 900000

theorem sum_gaps {U : ℝ → ℝ} (hU : Continuous U) {a b : ℝ} {ls : List ℝ}
    (hs : (a :: ls).Pairwise (· ≤ ·))
    (he : ∀ t ∈ a :: ls, t ≤ b)
    (hg : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ t ∈ ls, t ∉ Ioo x y) →
      gain (y-x) ≤ ∫ u in x..y, U u) :
    0.384 * 0.997^2 * (π/7*(b-a) - ((ls.length:ℝ)+1)*(π/7)^2) ≤
      ∫ u in a..b, U u := by
  induction ls generalizing a with
  | nil =>
    simpa [gain] using hg a b le_rfl (he a (by simp)) le_rfl (by simp)
  | cons t ls ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    have hat : a ≤ t := ha t (by simp)
    have h₁ := hg a t le_rfl hat (he t (by simp)) (by
      intro u hu h
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h.2.false
      exact h.2.not_ge ((List.pairwise_cons.mp ht).1 u hu))
    have h₂ := ih ht (fun u hu => he u (List.mem_cons_of_mem _ hu))
      (fun x y hx hxy hy hm => hg x y (hat.trans hx) hxy hy (by
        intro u hu h
        rcases List.mem_cons.mp hu with rfl|hu
        · exact h.1.not_ge hx
        exact hm u hu h))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hU.intervalIntegrable a t) (hU.intervalIntegrable t b)]
    unfold gain at h₁
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem circle_lower {U : ℝ → ℝ} (hU : Continuous U) {a : ℝ} {ls : List ℝ}
    (hs : (a :: ls).Pairwise (· ≤ ·)) (hn : (a :: ls).length ≤ 7)
    (he : ∀ t ∈ a :: ls, t ≤ a + 2*π)
    (hg : ∀ x y, a ≤ x → x ≤ y → y ≤ a + 2*π → (∀ t ∈ ls, t ∉ Ioo x y) →
      gain (y-x) ≤ ∫ u in x..y, U u) :
    2 * π * 0.0846 ≤ ∫ u in a..a + 2*π, U u := by
  refine le_trans ?_ (sum_gaps hU hs he hg)
  rw [List.length_cons] at hn
  have hn' : (ls.length:ℝ) + 1 ≤ 7 := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hn' (sq_nonneg (π/7))
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_d2.le pi_pos.le,pi_pos]

theorem same_angle {a : ℝ} {z : ℂ} (hz : z.im ∈ Ioo a (a+2*π))
    (ha : (Complex.exp z).arg ∈ Icc a (a+2*π)) : (Complex.exp z).arg = z.im := by
  obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z))
  have he := congrArg Complex.im e
  simp only [Complex.log_im,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.intCast_re,
    Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,
    Complex.re_ofNat,Complex.im_ofNat] at he
  rcases lt_trichotomy n 0 with h|h|h
  · have hn : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hn pi_pos.le,ha.1,hz.2]
  · subst n; simpa using he
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right hn pi_pos.le,ha.2,hz.1]

theorem angles {f : ℂ → ℂ} {A B : Multiset ℂ} (hd : Data f A B)
    (hn : 0 < A.card + B.card) (hm : A.card + B.card ≤ 7) :
    ∃ (a : ℝ) (ls : List ℝ), (a :: ls).Pairwise (· ≤ ·) ∧ (a :: ls).length ≤ 7 ∧
      (∀ t ∈ a :: ls, t ≤ a + 2*π) ∧
      ∀ x y, a ≤ x → y ≤ a + 2*π → (∀ t ∈ ls, t ∉ Ioo x y) → Clear f x y := by
  classical
  let M := (A+B).map Complex.arg
  have hs := M.pairwise_sort (· ≤ ·)
  have he : (M.sort (· ≤ ·)).length = A.card + B.card := by simp [M]
  have ha (t : ℝ) : t ∈ M.sort (· ≤ ·) ↔ ∃ z ∈ marked f, Complex.arg z = t := by
    simp only [M,Multiset.mem_sort, Multiset.mem_map,Multiset.mem_add,hd.marked_iff]
  cases h : M.sort (· ≤ ·) with
  | nil => simp [h] at he; omega
  | cons a ls =>
    rw [h] at hs he
    simp only [h] at ha
    have hu : ∀ t ∈ a :: ls, t ≤ a + 2*π := by
      intro t ht
      obtain ⟨u,_,rfl⟩ := (ha t).mp ht
      obtain ⟨v,_,e⟩ := (ha a).mp (by simp)
      rw [← e]
      exact (Complex.arg_lt_arg_add_two_pi u v).le
    refine ⟨a,ls,hs,he.le.trans hm,hu,?_⟩
    intro x y hx hy hgap z hz hz'
    have ht := (ha _).mpr ⟨_,hz',rfl⟩
    have hl : a ≤ (Complex.exp z).arg := by
      rcases List.mem_cons.mp ht with ht|ht
      · exact ht.ge
      · exact (List.pairwise_cons.mp hs).1 _ ht
    have e := same_angle (show z.im ∈ Ioo a (a+2*π) from
      ⟨hx.trans_lt hz.2.1,hz.2.2.trans_le hy⟩) ⟨hl,hu _ ht⟩
    rw [e] at ht
    rcases List.mem_cons.mp ht with ht|ht
    · exact hz.2.1.not_ge (ht.le.trans hx)
    · exact hgap z.im ht hz.2

end Goldberg.Outer
