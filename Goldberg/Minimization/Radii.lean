import Goldberg.Definitions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Goldberg
open Set Complex
open scoped ComplexConjugate
variable {f h : ℂ → ℂ} {a b s u : ℂ}

private theorem unit_mul {u z : ℂ} (hu : ‖u‖ = 1) : ‖u*z‖ = ‖z‖ := by
  rw [norm_mul,hu,one_mul]

theorem Rotated.norm_set (he : Rotated f h) :
    (fun z : ℂ => ‖z‖) '' marked f = (fun z : ℂ => ‖z‖) '' marked h := by
  obtain ⟨u,hu,he⟩ := he
  ext r
  constructor
  · rintro ⟨z,⟨hz,hzv⟩,rfl⟩
    refine ⟨u*z,⟨mem_disk.mpr ((unit_mul hu).trans_lt (mem_disk.mp hz)),?_⟩,unit_mul hu⟩
    rwa [he hz] at hzv
  · rintro ⟨z,⟨hz,hzv⟩,rfl⟩
    have hn : ‖u⁻¹*z‖ = ‖z‖ := unit_mul (by rw [norm_inv, hu, inv_one])
    have hm := mem_disk.mpr (hn.trans_lt (mem_disk.mp hz))
    have heq : f (u⁻¹*z) = h z := by
      rw [he hm]
      change h (u*(u⁻¹*z)) = h z
      rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))]
    exact ⟨u⁻¹*z,⟨hm,by rwa [heq]⟩,hn⟩

theorem Rotated.radius (he : Rotated f h) : Goldberg.radius f = Goldberg.radius h :=
  congrArg sSup he.norm_set

theorem ExtremalForm.radius (he : ExtremalForm f h) : Goldberg.radius f = Goldberg.radius h := by
  rcases he with h1 | h2
  · exact h1.radius
  · simpa only [radius_swap] using h2.radius

end Goldberg
