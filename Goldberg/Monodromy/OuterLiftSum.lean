import Goldberg.Monodromy.OuterLift
import Goldberg.DerivativeBounds.ModeSumLift
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Goldberg.Monodromy.OuterLiftExtend
import Mathlib.Data.Multiset.Sort

noncomputable section
namespace Goldberg.Outer
open Set Real
set_option maxHeartbeats 900000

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
