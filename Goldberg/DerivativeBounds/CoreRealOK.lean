import Goldberg.DerivativeBounds.CoreRealCast
import Goldberg.DerivativeBounds.CoreRealWindow

/-! A checked rational interval gives a pointwise real estimate, with positive
majorants and convergent tails, for every parameter in that interval. -/
noncomputable section
namespace Goldberg.Cert
open Annular

private theorem scale_lt {u e : ℚ} (hu : u*e < 70000000) :
    ((u:ℝ)/10000) * ((e:ℝ)/10000) / 0.7 < 1 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr hu
  push_cast at h
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<0.7)).mpr
  linarith

private theorem budget {second : Bool} {p s e u v m a b c d goal : ℚ}
    (h : ok second p s e u v m a b c d goal) :
    let t : ℝ := time second
    let C : ℝ := size second
    let P : ℝ := (p:ℝ)/10000
    let S : ℝ := (s:ℝ)/10000
    let E : ℝ := (e:ℝ)/10000
    let N := terms second
    let D := degree second
    (m:ℝ) * P / (1-0.026)^2 +
      sideBound 0.0255 0.026 0.7 t C P S E ((u:ℝ)/10000) N D true a b +
      sideBound 0.0255 0.026 0.7 t C P S E ((v:ℝ)/10000) N D false c d < (goal:ℝ) := by
  let T := time second
  let C := size second
  let N := terms second
  let D := degree second
  have hD : D ≤ 6 := by cases second <;> decide
  have hi : m*p/10000/(1-R)^2 +
      side T C (p/10000) (s/10000) (e/10000) (u/10000) N D true a b +
      side T C (p/10000) (s/10000) (e/10000) (v/10000) N D false c d < goal := h.2.2
  have hc := (Rat.cast_lt (K := ℝ)).mpr hi
  rw [Rat.cast_add,Rat.cast_add,side_cast _ _ _ _ _ _ _ _ _ _ _ hD,
    side_cast _ _ _ _ _ _ _ _ _ _ _ hD] at hc
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_ofNat,r_cast,R_cast,U_cast, mul_div_assoc] using hc

theorem row_estimate {second : Bool} {l f p s e u v m a b c d goal : ℚ}
    {B ξ : ℝ} (hin : inputs second l f p s e u v)
    (hok : ok second p s e u v m a b c d goal)
    (hL : (lo second:ℝ) ≤ B) (hH : B ≤ (hi second:ℝ))
    (hl : (l:ℝ)*B/100 ≤ ξ) (hf : ξ ≤ (f:ℝ)*B/100) :
    RowEstimate 0.0255 0.026 0.7 (time second) (size second) m a b c d goal
      (terms second) (degree second) B ξ := by
  have hw := window_of_inputs hin
  obtain ⟨hP,hS,hup,hun⟩ := hw.controls hL hH hl hf
  have hC : (0:ℝ) < size second := by cases second <;> norm_num [size]
  have ht : (0:ℝ) < time second := by linarith [hw.tmin]
  exact ⟨_,_,_,_,_, by norm_num, by norm_num, by norm_num, ht,hC,
    hw.Ppos,hw.Spos,hw.Epos,hw.uppos,hw.unpos,by norm_num,hw.tmin,hw.tmax,
    scale_lt hok.1,scale_lt hok.2.1,hP,hS,hw.exp,hup,hun,budget hok⟩

end Goldberg.Cert
