import Goldberg.SurgeryCalculus
import Goldberg.SurgeryInverse
import Goldberg.SurgeryOuterModes
import Goldberg.SurgeryTraceSpace

/-! An algebraic hypothesis independent of the competitor, its critical order
and the prescribed first variation. The norm on the coordinate is the
one expected from scaling the positive modes at the outer rim. -/
noncomputable section
namespace Goldberg.Surgery
open Metric

def LaurentAlgebra : Prop :=
  ∀ (c : ℂ) (ρ r : ℝ), 0 < ρ → ρ < r → ‖c‖ + r < 1 →
    ∃ (E : Type) (_iR : NormedRing E) (_iU : NormOneClass E)
      (_iA : NormedAlgebra ℂ E) (_iB : NormedAlgebra ℝ E) (_iT : IsScalarTower ℝ ℂ E)
      (_iC : CompleteSpace E) (L : LaurentCoordinates E c ρ r),
      ‖L.z - algebraMap ℂ E c‖ ≤ r ∧
      ∀ w ∈ overlap c ρ r, ∃ e : E →ₐ[ℂ] ℂ,
        (∀ v, L.e w v = e v) ∧ ∀ v, ‖e v‖ ≤ ‖v‖

theorem LaurentAlgebra.trace (h : LaurentAlgebra) : TraceConstruction := by
  intro f c R hf _ hR h1 hd
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  obtain ⟨ρ,hp,hρ⟩ := exists_between hr
  have hcr : ‖c‖ + r < 1 := by linarith
  obtain ⟨E,iR,iU,iA,iB,iT,iC,L,hz,he⟩ := h c ρ r hp hρ hcr
  let T := L.toTraceSpace hp hρ hcr
  have hc : Characters T := he
  have hb : ‖T.z - algebraMap ℂ E c‖ ≤ r := hz
  have ha : ‖T.z‖ < 1 := by
    have hq := norm_le_norm_sub_add T.z (algebraMap ℂ E c)
    rw [norm_algebraMap'] at hq
    linarith
  have hu : T.Compositions disk := hc.compositions (a := 0) (R := 1) (by simpa using ha)
  have hv : T.Compositions (ball c R) := hc.compositions (hb.trans_lt hr')
  exact ⟨ρ,r,hp,hρ,hr',E,inferInstance,inferInstance,iC,T,
    T.substitutions hc.multipliers hu hv hp hρ hr' h1 hf hd⟩

theorem LaurentAlgebra.seam (h : LaurentAlgebra) : SeamConstruction := TraceConstruction.seam (LaurentAlgebra.trace h)

end Goldberg.Surgery
#print axioms Goldberg.Surgery.LaurentAlgebra.seam
