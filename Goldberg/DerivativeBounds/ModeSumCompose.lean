import Goldberg.DerivativeBounds.ModeSumBounds
import Goldberg.DerivativeBounds.ModeSumReverse

/-! The (3,2) covering uses the same H₃, Y and Z as (3,1). -/
noncomputable section
namespace Goldberg.Annular
open Set
variable {f H Y Z : ℂ → ℂ} {J U C a b c d : ℝ} {n : ℕ}

theorem Through.swap (hf : Through f H J) : Through (Goldberg.swap f) (Goldberg.swap H) J := by
  obtain ⟨L,hL,hG,he⟩ := hf
  exact ⟨L,hL,hG,fun z hz => congrArg (fun x => 1-x) (he z hz)⟩

theorem Through.presentation (hf : Through f H J)
    (hy : ModelLog H n J Y) (he : Envelope Y J 0.7 C a b c d) :
    Presentation f n J C a b c d := by
  obtain ⟨L,hL,hG,hf⟩ := hf
  exact ⟨L,Y,hL,hG,hy.1,fun z hz => (hf z hz).trans (hy.2 _ (hG z hz)),he⟩

theorem Through.reverse_zero (hf : Through f (reverseCover J H) J) (hj : 0 < J) (hj' : J < 1)
    (hy : ModelLog H n J Y) (he : Envelope Y J 0.7 C a b c d) :
    Presentation f n J C c d a b := by
  let e : ℂ := Complex.log (1 / (J:ℂ)^n)
  have hJ := Complex.ofReal_ne_zero.mpr hj.ne'
  have h : Complex.exp e = 1 / (J:ℂ)^n :=
    Complex.exp_log (div_ne_zero one_ne_zero (pow_ne_zero _ hJ))
  refine hf.presentation ⟨hy.1.reverse hj e (-1),?_⟩ (he.reverse hy.1 hj hj' e (-1) (by simp))
  intro w hw
  have hw₀ := norm_pos_iff.mp (hj.trans hw.1)
  rw [reverseCover,hy.2 _ (inv_mem hj hw),Complex.exp_add,h,neg_one_mul,Complex.exp_neg,div_pow]
  field_simp

theorem Through.reverse_one (hf : Through f (reverseCover J H) J) (hj : 0 < J) (hj' : J < 1)
    (hy : ModelLog H 3 J Y) (hz : ModelLog (Goldberg.swap H) 1 J Z)
    (he : Envelope (fun w => Z w - Y w) J 0.7 C a b c d) :
    Presentation (Goldberg.swap f) 2 J C c d a b := by
  have ht : HolAnn J (fun w => Z w - Y w) := fun w hw => (hz.1 w hw).sub (hy.1 w hw)
  let e : ℂ := Complex.log ((-1) / (J:ℂ)^2)
  have hJ := Complex.ofReal_ne_zero.mpr hj.ne'
  have h : Complex.exp e = (-1) / (J:ℂ)^2 :=
    Complex.exp_log (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hJ))
  refine hf.swap.presentation ⟨ht.reverse hj e 1,?_⟩ (he.reverse ht hj hj' e 1 (by simp))
  intro w hw
  have hw₀ := norm_pos_iff.mp (hj.trans hw.1)
  have hH : H ((J:ℂ)/w) ≠ 0 := by
    rw [hy.2 _ (inv_mem hj hw)]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hJ hw₀)) (Complex.exp_ne_zero _)
  have hm : Goldberg.swap (reverseCover J H) w =
      -Goldberg.swap H ((J:ℂ)/w) / H ((J:ℂ)/w) := by
    simp only [Goldberg.swap,reverseCover]
    field_simp
    ring
  rw [hm,hz.2 _ (inv_mem hj hw),hy.2 _ (inv_mem hj hw),pow_one,Complex.exp_add,
    h,one_mul,Complex.exp_sub,div_pow]
  field_simp

theorem TwoModel.split (hm : TwoModel H Y) (h : SplitLifts H) : SplitPresentation := by
  intro f a b s ht hab hr
  exact (h ht hab hr).presentation hm.logY hm.envY

theorem ThreeModel.three (hm : ThreeModel H Y Z) (h : ThreeLifts H) : ThreePresentation := by
  intro f A B hd h3 hn hn' hr
  obtain ⟨h₁,h₂⟩ := h hd h3 hn hn' hr
  have hj : 0 < innerRadius 5 := Real.exp_pos _
  have hj' : innerRadius 5 < 1 := by
    have ha := Real.arcosh_pos (show (1:ℝ) < 5 by norm_num)
    rw [innerRadius,Real.exp_lt_one_iff,neg_lt_zero]
    positivity
  exact ⟨fun hb =>
    ⟨(h₁ hb).presentation hm.logY hm.envY,
     (h₁ hb).swap.presentation hm.logZ hm.envZ⟩,
    fun hb =>
    ⟨(h₂ hb).reverse_zero hj hj' hm.logY hm.envY,
     (h₂ hb).reverse_one hj hj' hm.logY hm.logZ hm.envZY⟩⟩

theorem TwoModel.bounds_split (hm : TwoModel H Y) (h : SplitLifts H) : BoundsSplit :=
  mode_bounds_split (hm.split h)

theorem ThreeModel.bounds_three (hm : ThreeModel H Y Z) (h : ThreeLifts H) : BoundsThree :=
  mode_bounds_three (hm.three h)

end Goldberg.Annular
