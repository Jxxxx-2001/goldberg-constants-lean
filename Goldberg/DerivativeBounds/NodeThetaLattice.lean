import Goldberg.DerivativeBounds.NodeThetaAxes

/-! Splitting a product of two theta series along the parity of the sum
of the two lattice coordinates. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real

private def lattice : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ (ℤ × ℤ) where
  toFun
    | Sum.inl (k,l) => (k+l,k-l)
    | Sum.inr (k,l) => (k+l+1,k-l)
  invFun := fun (x,y) =>
    if (x+y)%2 = 0 then Sum.inl ((x+y)/2,(x-y)/2) else Sum.inr ((x+y-1)/2,(x-y-1)/2)
  left_inv := by
    rintro (⟨k,l⟩|⟨k,l⟩)
    · change (if (k+l+(k-l))%2 = 0 then _ else _) = _
      rw [ite_eq_left (by omega)]
      congr 2 <;> omega
    · change (if (k+l+1+(k-l))%2 = 0 then _ else _) = _
      rw [ite_eq_right (by omega)]
      congr 2 <;> omega
  right_inv := by
    rintro ⟨x,y⟩
    dsimp only
    split_ifs <;> apply Prod.ext <;> dsimp <;> omega

theorem product_sum {f g : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem square_split {f : ℤ → ℂ} {a b c : ℂ} (hf : HasSum f a)
    (he : HasSum (fun p : ℤ × ℤ => f (p.1+p.2) * f (p.1-p.2)) b)
    (ho : HasSum (fun p : ℤ × ℤ => f (p.1+p.2+1) * f (p.1-p.2)) c) :
    a^2 = b+c := by
  rw [sq]
  apply (product_sum hf hf).unique
  apply lattice.hasSum_iff.mp
  exact HasSum.sum he ho

def integralTerm (τ : ℂ) (k : ℤ) := exp (π * I * (k:ℂ)^2 * τ)
def halfTerm (τ : ℂ) (k : ℤ) := exp (π * I * ((k:ℂ)+1/2)^2 * τ)

theorem integral_series {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (integralTerm τ) (jacobiTheta τ) := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  refine (hasSum_jacobiTheta₂_term 0 hτ).congr_fun ?_
  intro k
  simp [jacobiTheta₂_term,integralTerm]

theorem half_series {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (halfTerm τ) (halfTheta τ) := by
  unfold halfTheta
  refine ((hasSum_jacobiTheta₂_term _ hτ).mul_right _).congr_fun ?_
  intro k
  unfold jacobiTheta₂_term halfTerm
  rw [← exp_add]
  congr 1
  ring

end Goldberg.Node
