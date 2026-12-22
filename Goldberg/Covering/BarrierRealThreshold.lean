import Goldberg.Covering.Barrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Transfer the fixed rational cutoff certificate to the inverse tangent and
harmonic-measure coordinate. -/
noncomputable section
namespace Goldberg.Barrier
open Real Set

theorem cubic_lt_arctan {x : ℝ} (hx : 0 < x) : x - x^3/3 < arctan x := by
  let F := fun t : ℝ => arctan t - (t - t^3 / 3)
  have h : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · unfold F
      fun_prop
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have d := (hasDerivAt_arctan t).sub ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 3))
    change 0 < deriv (fun t : ℝ => arctan t - (t - t^3 / 3)) t
    erw [d.deriv]
    norm_num
    field_simp
    nlinarith [pow_pos ht0 4]
  have h' := h (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from mem_Ici.mpr hx.le) hx
  simpa [F, sub_pos] using h'

def centerFactor : ℝ :=
  ↑(poles.foldl (fun x (p,c) => x+4*c/(p^2-2)) (2*b))

theorem certified_center_value : (val : ℝ) < √2 * centerFactor := by
  obtain ⟨hs,hsq,hv,_⟩ := threshold
  have hsp : (0:ℝ) < s := by exact_mod_cast hs
  have hs2 : (s:ℝ)^2 < 2 := by exact_mod_cast hsq
  have hsr : (s:ℝ) < √2 := (lt_sqrt hsp.le).mpr hs2
  have hvl : (0:ℝ) < val := by exact_mod_cast hv
  have he : (val:ℝ) = (s:ℝ) * centerFactor := by
    unfold val centerFactor
    rw [Rat.cast_mul]
  rw [he] at hvl ⊢
  exact mul_lt_mul_of_pos_right hsr (pos_of_mul_pos_right hvl hsp.le)

theorem certified_angle {u : ℝ} (hu : √2 * centerFactor ≤ u) :
    π / 4 * (1-u) < arctan 0.0253 := by
  obtain ⟨_,_,_,h₁,h₂⟩ := threshold
  have hv : (val:ℝ) < 1 := by exact_mod_cast h₁
  have hcut : (cutoff:ℝ) = 0.0253 := by norm_num [cutoff]
  have hh : (31416 / 40000 : ℝ) * (1 - val) < (cutoff:ℝ) - (cutoff:ℝ)^3 / 3 := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr h₂
    push_cast at hh
    exact hh
  rw [hcut] at hh
  calc
    _ ≤ π / 4 * (1 - val) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (certified_center_value.le.trans hu) _)
        (by positivity)
    _ < (31416 / 40000 : ℝ) * (1 - val) :=
      mul_lt_mul_of_pos_right (by linarith [pi_lt_d4]) (sub_pos.mpr hv)
    _ < _ := hh.trans (cubic_lt_arctan (by norm_num))

theorem certified_cutoff {u : ℝ} (hu : √2 * centerFactor ≤ u) (hu' : u ≤ 1) :
    tan (π / 4 * (1-u)) < 0.0253 := by
  have ht := certified_angle hu
  have h0 : 0 ≤ π / 4 * (1-u) := mul_nonneg (by positivity) (sub_nonneg.mpr hu')
  have hmono := strictMonoOn_tan (show π / 4 * (1-u) ∈ Ioo (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos],ht.trans (arctan_lt_pi_div_two _)⟩)
    ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩ ht
  simpa only [tan_arctan] using hmono
end Goldberg.Barrier
