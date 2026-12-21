import Goldberg.Reduction
import Goldberg.TraceGeometry
import Goldberg.TwoPointInput
import Goldberg.SurgeryModel

/-! Reduction of the Goldberg conjecture to geometric and analytic hypotheses. -/
noncomputable section
namespace Goldberg
open Set Words

/-- Supply the lift of the outer loop and, in the exceptional trace case,
the trial energy estimate on the slit ring. -/
def OuterGeometry : Prop :=
  ∀ {f : ℂ → ℂ} {A B : Multiset ℂ}, Data f A B →
    0 < B.card → B.card < A.card → radius f ≤ 0.0255 →
    ∃ w : Runs, runSums w = ((A.card : ℤ),(B.card : ℤ)) ∧
      (6 ≤ (runMatrix w).trace.natAbs →
        AnnulusLift ((runMatrix w).trace.natAbs / (2:ℝ))) ∧
      ((runMatrix w).trace.natAbs = 14 → StarEnergy)

theorem OuterGeometry.trace (hg : OuterGeometry) : OuterTrace := by
  intro f A B hd hn hm hr
  obtain ⟨w,hs,hl,he⟩ := hg hd hn hm hr
  have ht := six_le_absTrace
    (show (runSums w).1 > (runSums w).2 by rw [hs]; dsimp; omega)
    (show 0 < (runSums w).2 by rw [hs]; dsimp; omega)
  exact ⟨w,hs,lt_of_le_of_ne (lift_trace (hl ht)) (fun e => no_star (he e))⟩

/-- A concrete space and its substitution operators may be chosen locally. -/
def SeamConstruction : Prop :=
  ∀ {f : ℂ → ℂ} {a b s c : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    ‖c‖ < radius f → deriv f c = 0 → c ≠ a → c ≠ b → c ≠ s →
    ∀ d : ℂ × ℂ, ∃ (E : Type) (_iG : NormedAddCommGroup E) (_iN : NormedSpace ℝ E)
      (_iC : CompleteSpace E), Nonempty (Surgery.SeamModel E f c d)

theorem SeamConstruction.surgery (hm : SeamConstruction) : LocalSurgery := by
  intro f a b s c ht hab hr hc hd hca hcb hcs d
  obtain ⟨E,instG,instN,instC,⟨m⟩⟩ := hm ht hab hr hc hd hca hcb hcs d
  exact m.realize (Data.holo ht)

/-- Seven inputs, grouped according to the mathematical proof. -/
theorem goldberg_of_geometric_inputs
    (candidate : ∃ μ h, Canonical μ h ∧ μ < 0.0253)
    (peripheral : PeripheralTrace)
    (outer : OuterGeometry)
    (three : BoundsThree)
    (split : BoundsSplit)
    (seam : SeamConstruction)
    (limits : IsClosed locus) :
    GoldbergConjecture :=
  goldberg_of_inputs candidate (fun hc _ => inclusion_of_peripheralTrace hc peripheral)
    outer.trace three split seam.surgery limits
end Goldberg
