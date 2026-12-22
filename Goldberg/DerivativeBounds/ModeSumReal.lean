import Goldberg.DerivativeBounds.AnnularLiftMode
import Goldberg.DerivativeBounds.AnnularTail

/-! Real-valued expressions in the finite loss formula. -/
noncomputable section
namespace Goldberg.Annular

def signedIndex (pos : Bool) (n : ℕ) : ℤ := if pos then (n : ℤ) else -(n : ℤ)

def amplitude (C U a b : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then a else if n = 2 then b else C / ((n : ℝ) * U^n)

def modeLoss (r R P S t : ℝ) (n D : ℕ) (pos : Bool) : ℝ :=
  ∑ i ∈ (Finset.range (D+1)).product (Finset.range (D+1)),
    geometricExpCoeff (n*P) t i.1 * geometricExpCoeff (n*S) (r/t) i.2 *
      (1 - projectionWeight (R/t) (signedIndex pos n + (i.1 : ℤ) - i.2))

def sideBound (r R U t C P S E scale : ℝ) (N D : ℕ) (pos : Bool) (a b : ℝ) : ℝ :=
  let z := scale*E/U
  let tail := C*z^(N+1)/(((N+1 : ℕ) : ℝ)*t*(1-z))
  (∑ j ∈ Finset.range N,
    amplitude C U a b (j+1) * scale^(j+1) * (E^(j+1)-modeLoss r R P S t (j+1) D pos)/t) + tail

end Goldberg.Annular
