import Goldberg.Monodromy.TwoPointNormalize
import Goldberg.Definitions.Double

noncomputable section
open Set UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus
open Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups

namespace Goldberg
namespace TwoPoint

def classOf {x : Omega} (α : Path x x) : FundamentalGroup Omega x :=
  .of (.mk α)

theorem label_of_transport {x : Omega} {e : lambdaPunctured ⁻¹' {x}}
    {α : Path x x} {g : Deck}
    (ht : lambdaPunctured_isCoveringMap.monodromy (.mk α) e =
      lambdaPunctured_quotientCovering.toPermFiber x g e) :
    liftLabel e (classOf α) = g := by
  apply MulOpposite.op_injective
  rw [liftLabel, MulOpposite.op_unop,
    lambdaPunctured_quotientCovering.fundamentalGroupToMulOpposite_apply_eq_iff]
  exact congrArg Subtype.val ht.symm

theorem label_pow {x : Omega} (e : lambdaPunctured ⁻¹' {x})
    (u : FundamentalGroup Omega x) (n : ℕ) :
    liftLabel e (u ^ n) = liftLabel e u ^ n := by
  simp only [liftLabel,map_pow,MulOpposite.unop_pow]

theorem label_mul {x : Omega} (e : lambdaPunctured ⁻¹' {x})
    (u v : FundamentalGroup Omega x) :
    liftLabel e (u*v) = liftLabel e v * liftLabel e u := by
  simp only [liftLabel,map_mul,MulOpposite.unop_mul]

/-- The trace input concerns the product loop. In the categorical convention
for π₁ the rightmost loop is traversed first. -/
def SmallTrace {x : Omega} (γ : FundamentalGroup Omega x) : Prop :=
  ∀ (e : lambdaPunctured ⁻¹' {x}) (N : SL(2, ℤ)), sl2zToPSL2R N = (liftLabel e γ).val →
    |Matrix.trace (N : Matrix (Fin 2) (Fin 2) ℤ)| ≤ 14

theorem inclusion_of_peripherals {U : Set ℂ} {μ : ℝ} {h : ℂ → ℂ}
    (F : C(U, Omega)) (hc : Canonical μ h)
    (a₀ : U) (α β : Path (F a₀) (F a₀))
    (hz : HasPeripheralLabel α zeroCuspDeck)
    (ho : HasPeripheralLabel β oneCuspDeck)
    (hgen : (FundamentalGroup.map F a₀).range ≤
      Subgroup.closure {classOf α ^ 2, classOf β})
    (ht : SmallTrace (classOf β * classOf α ^ 2)) :
    pointedRangeInclusion F (candidateMap hc) := by
  obtain ⟨e,k,ha,hb,_⟩ := peripheral_pair_at_common_lift α β hz ho
  obtain ⟨M,hm,hk⟩ := k.property
  have hu : liftLabel e (classOf α ^ 2) = zeroCuspDeck ^ 2 := by
    rw [label_pow, label_of_transport ha]
  have hv : (liftLabel e (classOf β)).val = sl2zToPSL2R (M * oneGenerator * M⁻¹) := by
    rw [label_of_transport hb,map_mul,map_mul,map_inv,hk]
    rfl
  apply inclusion_of_trace F hc a₀ e (classOf α ^ 2) (classOf β) hgen M hm hu hv
  apply ht e
  rw [label_mul, hu]
  change _ = (zeroCuspDeck ^ 2).val * (liftLabel e (classOf β)).val
  rw [hv]
  simp only [map_mul,map_inv,map_pow,mul_assoc]
  rfl

end TwoPoint

open TwoPoint

/-- Remaining external inputs for the coalesced case. -/
def PeripheralTrace : Prop :=
  ∀ {f : ℂ → ℂ} {a s : ℂ} (hf : Triple f a a s), radius f ≤ 0.0255 →
    ∃ (x : markedDisk a s) (α β : Path (hf.puncturedMap x) (hf.puncturedMap x)),
      HasPeripheralLabel α zeroCuspDeck ∧ HasPeripheralLabel β oneCuspDeck ∧
      (FundamentalGroup.map hf.puncturedMap x).range ≤
        Subgroup.closure {classOf α ^ 2, classOf β} ∧
      SmallTrace (classOf β * classOf α ^ 2)

theorem inclusion_of_peripheralTrace {μ : ℝ} {h : ℂ → ℂ}
    (hc : Canonical μ h) (htr : PeripheralTrace) : Inclusion hc := by
  intro f a s hf hr
  obtain ⟨x,α,β,hz,ho,hgen,ht⟩ := htr hf hr
  exact inclusion_of_peripherals hf.puncturedMap hc x α β hz ho hgen ht

end Goldberg
