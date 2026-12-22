import Goldberg.DerivativeBounds.NodeInversion
import Goldberg.DerivativeBounds.NodeSignal

/-! The nontrivial symmetry for the two-zero model, including its value at iσ. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular
open scoped Real ComplexConjugate

private theorem delta_sq : (d 2:ℂ)^2 = 2 := by
  rw [← ofReal_pow,d_sq (by decide)]
  norm_num

theorem exp_half : Real.exp (Real.arcosh (K 2)/2) = d 2 + 1 := by
  rw [K₂,d₂]
  have h : Real.exp (Real.arcosh 3 / 2) ^2 = (Real.sqrt 2+1)^2 := by
    rw [sq,← Real.exp_add,add_halves,Real.exp_arcosh (by norm_num : (1:ℝ)≤3)]
    have hh : Real.sqrt ((3:ℝ)^2-1) = 2*Real.sqrt 2 := by
      rw [show (3:ℝ)^2-1=2^2*2 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hh]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  nlinarith [Real.exp_pos (Real.arcosh 3/2), Real.sqrt_nonneg 2]

private theorem u_flip (t : ℝ) :
    u 2 (logMid 2 t)*u 2 (logMid 2 (π-t)) = -((d 2:ℂ)+1)^2 := by
  have he : slope 2 t + slope 2 (π-t) = Real.arcosh (K 2)/2 + Real.arcosh (K 2)/2 := by
    unfold slope
    have := Real.pi_pos
    field_simp
    ring
  rw [u_logMid (by decide),u_logMid (by decide),mul_mul_mul_comm,I_mul_I,
    ← ofReal_mul,← Real.exp_add,he,Real.exp_add,exp_half,ofReal_mul,ofReal_add,ofReal_one]
  ring

theorem Signal.turn {D : ℂ → ℂ} (h : Signal 2 true D) : halfTurn D (midRadius 2) := by
  intro z hz
  obtain ⟨t,rfl⟩ := circle_rep hz
  have he : -conj (exp (t*I)) = exp (((π-t:ℝ):ℂ)*I) := by
    rw [ofReal_sub,sub_mul,exp_sub,exp_pi_mul_I,← exp_conj,map_mul,conj_ofReal,
      conj_I,mul_neg,exp_neg,div_eq_mul_inv,neg_one_mul]
  have hp : 1 < (2:ℕ) := by decide
  have hx := logMid_mem hp t
  have hy := logMid_mem hp (π-t)
  rw [he,← exp_logMid,← exp_logMid,h _ hy,h _ hx]
  obtain ⟨ha,hb⟩ := flip_algebra delta_sq (plus_ne (u_im hp hx)) (plus_ne (u_im hp hy))
    (Complex.exp_ne_zero _) (u_flip t) ((Real.arcosh (K 2):ℂ)*d 2)
  simpa only [ProductAt,↓reduceIte,τ,cayley,Nat.cast_ofNat,reduced,multiplier,
    rate,← mul_assoc] using inverted_product ha hb

private theorem at_i :
    τ 2 (logMid 2 (π/2)) = 3+I ∧
    multiplier 2 (logMid 2 (π/2)) = (1-I)*((Real.arcosh 3*Real.sqrt 2/2:ℝ):ℂ) := by
  have hs : slope 2 (π/2) = Real.arcosh (K 2)/2 := by
    unfold slope
    have := Real.pi_pos
    field_simp
  have hu : u 2 (logMid 2 (π/2)) = ((d 2:ℂ)+1)*I := by
    rw [u_logMid (by decide),hs,exp_half,ofReal_add,ofReal_one]
  have hn := plus_ne (u_im (by decide : 1 < (2:ℕ)) (logMid_mem (by decide) (π/2)))
  rw [hu] at hn
  have hd := delta_sq
  have hi := I_sq
  rw [τ,cayley,multiplier,hu,← d₂,← K₂,ofReal_div,ofReal_mul,ofReal_ofNat,Nat.cast_ofNat,
    add_comm 1 (_*I)]
  constructor
  · field_simp
    linear_combination I*hd - ((d 2:ℂ)+1)*hi
  · field_simp
    ring_nf
    simp only [show (d 2:ℂ)^3 = 2*(d 2:ℂ) by rw [pow_succ,hd],show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul],I_sq,hd]
    ring

theorem Signal.central {D : ℂ → ℂ} (h : Signal 2 true D) :
    D (midRadius 2 * I) = (1-I)*y₀ := by
  have he := exp_logMid 2 (π/2)
  rw [ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I] at he
  have ht : ((jacobiTheta I).re:ℂ) = jacobiTheta I := by
    apply Complex.ext <;> simp [theta_I_im]
  rw [← he,h _ (logMid_mem (by decide) _),at_i.1,at_i.2,ProductAt,ite_eq_left (by rfl : true = true),
    shifted_theta,y₀,ofReal_mul,ofReal_pow,ht,mul_assoc]

end Goldberg.Node
