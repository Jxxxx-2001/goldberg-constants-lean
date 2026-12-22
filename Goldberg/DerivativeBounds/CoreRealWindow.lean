import Goldberg.DerivativeBounds.CoreRealStatement
import Goldberg.DerivativeBounds.CoreRealExp
import Mathlib.Tactic.Positivity

/-! Turn the rational endpoint checks into true exponential and Laurent input
bounds at every interior value of the splitting parameter. -/
noncomputable section
namespace Goldberg.Cert

def time (second : Bool) : ℚ := if second then 17/100 else 14/100
def lo (second : Bool) : ℚ := if second then 1929/1000 else 636/1000
def hi (second : Bool) : ℚ := if second then 193/100 else 637/1000
def size (second : Bool) : ℚ := if second then 59 else 66
def terms (second : Bool) := if second then 5 else 3
def degree (second : Bool) := if second then 6 else 4

@[simp] theorem r_cast : (r : ℝ) = 0.0255 := by norm_num [r]
@[simp] theorem R_cast : (R : ℝ) = 0.026 := by norm_num [R]
@[simp] theorem U_cast : (U : ℝ) = 0.7 := by norm_num [U]

structure Window (t L H l f P S E up un : ℝ) : Prop where
  left : 0 ≤ l
  middle : l < f
  right : f ≤ 100
  tmin : 2 * 0.026 < t
  tmax : t < 1
  Lpos : 0 < L
  Ppos : 0 < P
  Spos : 0 < S
  Epos : 0 < E
  uppos : 0 < up
  unpos : 0 < un
  pos : 2*H*(f+0.0255*(100-f))/(1-0.0255^2) ≤ P*100
  neg : 2*H*(100-l+0.0255*l)/(1-0.0255^2) ≤ S*100
  exp : Real.exp (P*t/(1-t)+S*0.0255/(t-0.0255)) ≤ E
  up_exp : t ≤ up * Real.exp (l*L/100)
  un_exp : 0.0255/t ≤ un * Real.exp ((100-f)*L/100)

set_option maxHeartbeats 600000 in
theorem window_of_inputs {second : Bool} {l f p s e u v : ℚ}
    (h : inputs second l f p s e u v) :
    Window (time second) (lo second) (hi second) l f
      (p/10000) (s/10000) (e/10000) (u/10000) (v/10000) := by
  let t := time second
  let L := lo second
  let H := hi second
  let y := (p*t/(1-t)+s*r/(t-r))/10000
  obtain ⟨hl,hf,hf',ht,_,ht',hL,_,_,hp,hs,he,hu,hv,hP,hS,hy,hy',hE,hup,hun⟩ := h
  have ht₀ : (2:ℚ)*R < t := ht
  have hL₀ : 0 < L := hL
  have hP₀ : 2*H*(f+r*(100-f))/(1-r^2) ≤ p/100 := hP
  have hS₀ : 2*H*(100-l+r*l)/(1-r^2) ≤ s/100 := hS
  have hE₀ : partialExp y + 2*y^13/6227020800 ≤ e/10000 := hE
  have hup₀ : t ≤ u/10000*partialExp (l*L/100) := hup
  have hun₀ : r/t ≤ v/10000*partialExp ((100-f)*L/100) := hun
  have lt' : 0 ≤ l*L/100 := by positivity
  have rt : 0 ≤ (100-f)*L/100 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hf') hL₀.le) (by norm_num)
  have up' : (0:ℝ) < (u:ℝ)/10000 := div_pos (Rat.cast_pos.mpr hu) (by norm_num)
  have un' : (0:ℝ) < (v:ℝ)/10000 := div_pos (Rat.cast_pos.mpr hv) (by norm_num)
  refine ⟨Rat.cast_nonneg.mpr hl, Rat.cast_lt.mpr hf, ?_, ?_, ?_, Rat.cast_pos.mpr hL₀,
    div_pos (Rat.cast_pos.mpr hp) (by norm_num), div_pos (Rat.cast_pos.mpr hs) (by norm_num),
    div_pos (Rat.cast_pos.mpr he) (by norm_num), up', un', ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hf'
  · simpa only [Rat.cast_mul,Rat.cast_ofNat,R_cast] using
      (Rat.cast_lt (K := ℝ)).mpr ht₀
  · exact_mod_cast (show t < 1 from ht')
  · have hh := (Rat.cast_le (K := ℝ)).mpr hP₀
    push_cast at hh
    rw [r_cast] at hh
    linarith
  · have hh := (Rat.cast_le (K := ℝ)).mpr hS₀
    push_cast at hh
    rw [r_cast] at hh
    linarith
  · have hh := (partialExp_upper y hy hy').trans ((Rat.cast_le (K := ℝ)).mpr hE₀)
    have heq : (y:ℝ) = (p:ℝ)/10000*(t:ℝ)/(1-t) + (s:ℝ)/10000*0.0255/(t-0.0255) := by
      dsimp [y]
      push_cast
      rw [r_cast]
      ring
    rw [heq] at hh
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hh
  · have hh := (Rat.cast_le (K := ℝ)).mpr hup₀
    rw [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ up'.le
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using partialExp_lower _ lt'
  · have hh := (Rat.cast_le (K := ℝ)).mpr hun₀
    rw [Rat.cast_div,r_cast,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ un'.le
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat] using partialExp_lower _ rt

variable {t L H l f P S E up un B ξ : ℝ}

theorem Window.controls (hw : Window t L H l f P S E up un)
    (hL : L ≤ B) (hH : B ≤ H) (hl : l*B/100 ≤ ξ) (hf : ξ ≤ f*B/100) :
    2*(ξ+0.0255*(B-ξ))/(1-0.0255^2) ≤ P ∧
    2*(B-ξ+0.0255*ξ)/(1-0.0255^2) ≤ S ∧
    t*Real.exp (-ξ) ≤ up ∧ 0.0255/t*Real.exp (ξ-B) ≤ un := by
  have h1 : 0 ≤ f := hw.left.trans hw.middle.le
  have hd : (0:ℝ) < 1-0.0255^2 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hH
      (show 0 ≤ f+0.0255*(100-f) by linarith [hw.right])
    apply (div_le_iff₀ hd).mpr
    linarith [(div_le_iff₀ hd).mp hw.pos]
  · have h := mul_le_mul_of_nonneg_right hH
      (show 0 ≤ 100-l+0.0255*l by linarith [hw.left,hw.middle,hw.right])
    apply (div_le_iff₀ hd).mpr
    linarith [(div_le_iff₀ hd).mp hw.neg]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hw.up_exp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hL hw.left])) hw.uppos.le)
  · rw [show ξ-B = -(B-ξ) by ring,Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hw.un_exp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hw.right)])) hw.unpos.le)

end Goldberg.Cert
