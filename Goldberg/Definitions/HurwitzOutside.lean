import Goldberg.Monodromy.OuterLiftSource

/-! The outer circle winds once about either of the two marks. -/
noncomputable section
namespace Goldberg.Outer

theorem outside_single {a s : ℂ} (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255)
    (w : strip) (b : Bool) : Single (outsideCircle ha hs w) b := by
  let z (t : unitInterval) := (vertical w t : ℂ)
  let G (t : unitInterval) := 1 - pit a s b / Complex.exp (z t)
  have hp : ‖pit a s b‖ ≤ 0.0255 := by cases b <;> assumption
  have hG (t : unitInterval) : 0 < (G t).re := by
    unfold G
    rw [Complex.sub_re,Complex.one_re,sub_pos]
    apply (Complex.re_le_norm _).trans_lt
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero _))]
    exact hp.trans_lt (vertical w t).property.1
  have ht (t : unitInterval) : G t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hG t))
  have hn (t : unitInterval) : G t ≠ 0 := by
    intro h
    have h' := hG t
    simp [h] at h'
  have hz : Continuous z := continuous_subtype_val.comp (vertical w).continuous
  have hc : Continuous G :=
    continuous_const.sub (continuous_const.div (Complex.continuous_exp.comp hz)
      (fun _ => Complex.exp_ne_zero _))
  refine ⟨fun t => z t + Complex.log (G t),hz.add (hc.clog ht),?_,?_⟩
  · intro t
    change Complex.exp _ = Complex.exp (z t) - pit a s b
    rw [Complex.exp_add,Complex.exp_log (hn t)]
    unfold G
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · have h₀ : z 0 = w := by simp [z]
    have h₁ : z 1 = w.val + period := by simp [z,shift]
    have hper : Complex.exp (w.val + period) = Complex.exp w := Complex.exp_periodic _
    simp only [G,h₀,h₁,hper,add_sub_add_right_eq_sub,add_sub_cancel_left]

end Goldberg.Outer
