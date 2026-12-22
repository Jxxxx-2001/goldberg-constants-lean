import Goldberg.DerivativeBounds.NodeLow
import Goldberg.DerivativeBounds.NodeParity

/-! From estimates on the Euler derivative to the fixed logarithm models. -/
noncomputable section
namespace Goldberg.Node
open Complex Annular AddCircle MeasureTheory Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

def shifted (m : ℝ) (Φ : ℂ → ℂ) (w : ℂ) := m + euler Φ w

variable {J σ m : ℝ} {Φ : ℂ → ℂ}

theorem analytic (hf : HolAnn J Φ) {z : ℂ} (hz : ‖z‖ ∈ Ioo J 1) :
    AnalyticAt ℂ Φ z := by
  have hh : DifferentiableOn ℂ Φ ((fun w : ℂ => ‖w‖) ⁻¹' Ioo J 1) :=
    fun x hx => (hf x hx).differentiableWithinAt
  exact hh.analyticAt ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz)

theorem shifted_hol (hf : HolAnn J Φ) (m : ℝ) : HolAnn J (shifted m Φ) := by
  intro z hz
  exact (differentiableAt_id.mul (analytic hf hz).deriv.differentiableAt).const_add _

theorem shifted_zero (hσ : 0 < σ) (hσ' : σ ∈ Ioo J 1) (hf : HolAnn J Φ) (m : ℝ) :
    realMode (shifted m Φ) σ 0 = m := by
  have h := shift_coefficient (D := shifted m Φ) (Φ := Φ) (m := m) hσ
    (fun z hz => analytic hf (hz.symm ▸ hσ')) (fun _ _ => rfl) 0
  simp [realMode,h]

theorem middle_mem (hj : 0 < J) (hj' : J < 1) : Real.sqrt J ∈ Ioo J 1 := by
  have h := Real.sq_sqrt hj.le
  constructor <;> nlinarith [Real.sqrt_nonneg J]

local notation "J₂" => innerRadius 3
local notation "J₃" => innerRadius 5
local notation "σ₂" => Real.sqrt J₂
local notation "σ₃" => Real.sqrt J₃

theorem envelope_two (hf : HolAnn J₂ Φ)
    (hs : symmAt (shifted 2 Φ) σ₂)
    (hr : halfTurn (shifted 2 Φ) σ₂)
    (hi : circleMean (shifted 2 Φ) (J₂/0.7) ≤ 59)
    (hv : shifted 2 Φ (σ₂ * I) = (1-I)*y₀) :
    Envelope Φ J₂ 0.7 59 15 19 15 19 := by
  obtain ⟨ha,hb⟩ := Band.sigma_three
  have hj : 0 < J₂ := Real.exp_pos _
  have hsq := Real.sq_sqrt hj.le
  have h7 : J₂ < 0.7 := by nlinarith
  have ht := middle_mem hj (by linarith)
  have hp := hj.trans ht.1
  have hd := shifted_hol hf 2
  have hbnd := major_two hj ht hsq h7 hd hs hi hr
  refine envelope (D := shifted 2 Φ) hj hp hsq (fun z hz => analytic hf (hz.symm ▸ ht)) (fun _ _ => rfl)
    hs hbnd (low_two ha hb hbnd (shifted_zero hp ht hf 2) (parity hs hr) ?_)
  rwa [sample_eq hj ht hd hs norm_I]

structure Means (D : ℂ → ℂ) : Prop where
  symm : symmAt D σ₃
  inner : circleMean D (J₃/0.7) ≤ 66
  outer : circleMean D 0.7 ≤ 66

theorem envelope_three {a b : ℂ} {x y z t : ℝ} (hf : HolAnn J₃ Φ)
    (hs : Means (shifted m Φ)) (T : Table m a b x y z t)
    (ha : Close (shifted m Φ (σ₃ * ζ₅)) a)
    (hb : Close (shifted m Φ (σ₃ * ζ₅^2)) b) :
    Envelope Φ J₃ 0.7 66 x y z t := by
  obtain ⟨hl,hu⟩ := Band.sigma_five
  have hj : 0 < J₃ := Real.exp_pos _
  have hsq := Real.sq_sqrt hj.le
  have h7 : J₃ < 0.7 := by nlinarith
  have ht := middle_mem hj (by linarith)
  have hp := hj.trans ht.1
  have hd := shifted_hol hf m
  have hbnd := from_means hj ht hsq h7 hd hs.symm hs.inner hs.outer
  refine envelope (D := shifted m Φ) hj hp hsq (fun z hz => analytic hf (hz.symm ▸ ht)) (fun _ _ => rfl)
    hs.symm hbnd (T.low hl hu hbnd (shifted_zero hp ht hf m) ?_ ?_)
  · rwa [sample_eq hj ht hd hs.symm ζ₅_norm]
  · rwa [sample_eq hj ht hd hs.symm (show ‖ζ₅^2‖ = 1 by rw [norm_pow,ζ₅_norm,one_pow])]

end Goldberg.Node
