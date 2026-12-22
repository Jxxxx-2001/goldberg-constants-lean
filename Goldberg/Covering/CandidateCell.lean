import Goldberg.Covering.CandidateMirror

/-! Descent data for a single closed cell. Neither a global covering nor
a global holomorphic map is required as input. -/
noncomputable section
open Set UpperHalfPlane
namespace Goldberg.Candidate

structure CellChart (μ : ℝ) (P : ℍ → ℂ) : Prop where
  wall : ∀ z ∈ region, z ∉ inner → P (J • z) = P z
  maps : MapsTo P region (punctures μ)
  onto : SurjOn P region (punctures μ)
  inj : ∀ z ∈ region, ∀ w ∈ region, P z = P w →
    quotientChart H₂ z = quotientChart H₂ w

def reduction (z : ℍ) := (exists_region_rep z).choose
def rep (z : ℍ) := reduction z • z

theorem reduction_mem (z : ℍ) : reduction z ∈ H₂ := (exists_region_rep z).choose_spec.1

theorem rep_mem (z : ℍ) : rep z ∈ region := (exists_region_rep z).choose_spec.2

theorem rep_quot (z : ℍ) : quotientChart H₂ (rep z) = quotientChart H₂ z :=
  (chartCover H₂).map_smul (⟨_,reduction_mem z⟩ : H₂)

def extend (P : ℍ → ℂ) (z : ℍ) := P (rep z)

namespace CellChart

variable {μ : ℝ} {P : ℍ → ℂ} (h : CellChart μ P)
include h

theorem eq_iff {z w : ℍ} (hz : z ∈ region) (hw : w ∈ region) :
    P z = P w ↔ quotientChart H₂ z = quotientChart H₂ w := by
  refine ⟨h.inj z hz w hw, fun he => ?_⟩
  rcases paired_or_identical hw hz he with rfl | ⟨rfl,hi⟩
  · rfl
  · exact h.wall w hw hi

theorem extend_on_region : EqOn (extend P) P region := by
  intro z hz
  exact (h.eq_iff (rep_mem z) hz).mpr (rep_quot z)

theorem extend_eq_iff {z w : ℍ} :
    extend P z = extend P w ↔ quotientChart H₂ z = quotientChart H₂ w := by
  unfold extend
  rw [h.eq_iff (rep_mem z) (rep_mem w),rep_quot,rep_quot]

theorem extend_smul {g : Deck} (hg : g ∈ H₂) (z : ℍ) : extend P (g • z) = extend P z :=
  h.extend_eq_iff.mpr ((chartCover H₂).map_smul (⟨g,hg⟩ : H₂))

theorem extend_mem (z : ℍ) : extend P z ∈ punctures μ := h.maps (rep_mem z)

def q (z : ℍ) : punctures μ := ⟨extend P z,h.extend_mem z⟩

theorem q_surjective : Function.Surjective h.q := by
  intro w
  obtain ⟨z,hz,he⟩ := h.onto w.property
  exact ⟨z,Subtype.ext ((h.extend_on_region hz).trans he)⟩

theorem q_fiber {z w : ℍ} :
    h.q z = h.q w ↔ z ∈ MulAction.orbit H₂ w := by
  rw [← (chartCover H₂).apply_eq_iff_mem_orbit,← h.extend_eq_iff]
  exact Subtype.ext_iff

end CellChart
end Goldberg.Candidate
