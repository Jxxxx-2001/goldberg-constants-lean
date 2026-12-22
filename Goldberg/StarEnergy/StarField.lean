import Goldberg.StarEnergy.StarFlux
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! Green's inequality on a rectangle in logarithmic coordinates.
A holomorphic lift supplies the Cauchy–Riemann equations, so the two
interior correction terms from the coordinate estimates cancel. -/
noncomputable section
namespace Goldberg.Star
open Set MeasureTheory Complex
set_option maxHeartbeats 1600000

def pt (x y : ℝ) : ℂ := x + y*I

@[simp] theorem pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] theorem pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

abbrev Hol (D : ℝ) (W : ℂ → ℂ) (x y : ℝ) :=
  AnalyticAt ℂ W (pt x y) ∧ 0 < (W (pt x y)).re ∧ (W (pt x y)).re < D

variable {W : ℂ → ℂ} {x y D a b l r : ℝ}
theorem alongX (h : DifferentiableAt ℂ W (pt x y)) :
    HasDerivAt (fun t : ℝ => W (pt t y)) (deriv W (pt x y)) x := by
  have e : HasDerivAt (fun t : ℂ => W (t + y*I)) (deriv W (pt x y)) (x:ℂ) := by
    have ht := h.hasDerivAt.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const (y*I))
    simpa only [Function.comp_def, mul_one] using ht
  exact e.comp_ofReal

theorem alongY (h : DifferentiableAt ℂ W (pt x y)) :
    HasDerivAt (fun t : ℝ => W (pt x t)) (deriv W (pt x y)*I) y := by
  have e : HasDerivAt (fun t : ℂ => W (x + t*I)) (deriv W (pt x y)*I) (y:ℂ) := by
    have ht := h.hasDerivAt.comp (y:ℂ) (((hasDerivAt_id' (y:ℂ)).mul_const I).const_add (x:ℂ))
    simpa only [Function.comp_def,one_mul] using ht
  exact e.comp_ofReal

def H (W : ℂ → ℂ) (x y : ℝ) := (W (pt x y)).re
def X (W : ℂ → ℂ) (x y : ℝ) := (deriv W (pt x y)).re
def Y (W : ℂ → ℂ) (x y : ℝ) := -(deriv W (pt x y)).im
def K (W : ℂ → ℂ) (x y : ℝ) := (deriv (deriv W) (pt x y)).re

theorem derivs (h : AnalyticAt ℂ W (pt x y)) :
    HasDerivAt (fun t => H W t y) (X W x y) x ∧
    HasDerivAt (fun t => X W t y) (K W x y) x ∧
    HasDerivAt (H W x) (Y W x y) y ∧
    HasDerivAt (Y W x) (-K W x y) y ∧
    HasDerivAt (fun t => (W (pt x t)).im) (X W x y) y := by
  refine ⟨reCLM.hasFDerivAt.comp_hasDerivAt _ (alongX h.differentiableAt),
    reCLM.hasFDerivAt.comp_hasDerivAt _ (alongX h.deriv.differentiableAt),?_,?_,?_⟩
  · apply (reCLM.hasFDerivAt.comp_hasDerivAt _ (alongY h.differentiableAt)).congr_deriv
    simp [Y]
  · apply (imCLM.hasFDerivAt.comp_hasDerivAt _ (alongY h.deriv.differentiableAt)).neg.congr_deriv
    simp [K]
  · apply (imCLM.hasFDerivAt.comp_hasDerivAt _ (alongY h.differentiableAt)).congr_deriv
    simp [X]

def Good (D : ℝ) (W : ℂ → ℂ) (a b l r : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc l r, Hol D W x y

theorem regular (hw : Good D W a b l r) :
    Reg (H W) (Rect a b l r) ∧ Reg (X W) (Rect a b l r) ∧
    Reg (Y W) (Rect a b l r) ∧ Reg (K W) (Rect a b l r) := by
  have ht : Continuous (fun z : ℝ × ℝ => pt z.1 z.2) := by unfold pt; fun_prop
  have hs (z : ℝ × ℝ) (hz : z ∈ Rect a b l r) := (hw z.1 hz.1 z.2 hz.2).1
  refine ⟨fun z hz => ?_,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · exact (continuous_re.continuousAt.comp ((hs z hz).continuousAt.comp (f := fun u : ℝ × ℝ => pt u.1 u.2) (ht.continuousAt (x:=z)))).continuousWithinAt
  · exact (continuous_re.continuousAt.comp ((hs z hz).deriv.continuousAt.comp (f := fun u : ℝ × ℝ => pt u.1 u.2) (ht.continuousAt (x:=z)))).continuousWithinAt
  · exact (continuous_im.continuousAt.comp ((hs z hz).deriv.continuousAt.comp (f := fun u : ℝ × ℝ => pt u.1 u.2) (ht.continuousAt (x:=z)))).neg.continuousWithinAt
  · exact (continuous_re.continuousAt.comp ((hs z hz).deriv.deriv.continuousAt.comp (f := fun u : ℝ × ℝ => pt u.1 u.2) (ht.continuousAt (x:=z)))).continuousWithinAt

theorem flipReg {v : Plane} (h : Reg v (Rect a b l r)) :
    Reg (fun y x => v x y) (Rect l r a b) :=
  h.comp continuous_swap.continuousOn (show MapsTo Prod.swap (Rect l r a b) (Rect a b l r)
    from fun _ hz => ⟨hz.2,hz.1⟩)

def side (D : ℝ) (W : ℂ → ℂ) (a b y : ℝ) (v : ℝ → ℝ) :=
  ∫ x in a..b, F D (v x) (H W x y) * Y W x y

def face (D : ℝ) (W : ℂ → ℂ) (l r x : ℝ) (v : ℝ → ℝ) :=
  ∫ y in l..r, F D (v y) (H W x y) * X W x y

theorem rectangle (hab : a ≤ b) (hlr : l ≤ r) (hw : Good D W a b l r)
    (v : Plane) (p q : ℝ → ℝ) (hv : Reg v (Rect a b l r)) (hp : Continuous p)
    (hq : Continuous q) (dx : ∀ x y, HasDerivAt (fun t => v t y) (p y) x)
    (dy : ∀ x y, HasDerivAt (v x) (q x) y) :
    face D W l r b (v b) - face D W l r a (v a) +
    side D W a b r (fun x => v x r) - side D W a b l (fun x => v x l) ≤
    (b-a)*(∫ y in l..r, p y ^ 2) + (r-l)*(∫ x in a..b, q x ^ 2) := by
  obtain ⟨hh,hx,hy,hk⟩ := regular hw
  have h1 := direction (D:=D) hab hlr v (H W) (X W) (K W) p hv hh hx hk hp
    (fun x h₁ y h₂ => by
      obtain ⟨hc,hl,hu⟩ := hw x h₁ y h₂
      exact ⟨hl,hu,dx x y,(derivs hc).1,(derivs hc).2.1⟩)
  have h2 := direction (D:=D) hlr hab (fun y x => v x y) (fun y x => H W x y)
    (fun y x => Y W x y) (fun y x => -K W x y) q (flipReg hv) (flipReg hh) (flipReg hy)
    (flipReg hk).neg hq (fun y h₂ x h₁ => by
      obtain ⟨hc,hl,hu⟩ := hw x h₁ y h₂
      exact ⟨hl,hu,dy x y,(derivs hc).2.2.1,(derivs hc).2.2.2.1⟩)
  rw [← setIntegral_prod_swap] at h2
  simp only [Prod.fst_swap,Prod.snd_swap,mul_neg,integral_neg] at h2
  have sum := add_le_add h1 h2
  rw [add_add_add_comm,add_neg_cancel,add_zero] at sum
  rw [← add_sub_assoc] at sum
  exact sum

end Goldberg.Star
