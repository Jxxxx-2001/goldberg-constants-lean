import Goldberg.Covering.Dirichlet

/-! The Dirichlet problem in the coordinates of Theorem 1.1.
Only an unspecified finite bound on the open domain is assumed. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set InnerProductSpace

def paperQ := {z : ℂ | 0 < z.re ∧ z.re < 2 ∧ z.re < z.re ^ 2 + z.im ^ 2}
def paperSides := {z : ℂ | z ≠ 0 ∧ 0 ≤ z.re ∧ z.re ≤ 2 ∧ z.re ≤ z.re ^ 2 + z.im ^ 2}

/-- Boundary values refer to the continuous extension. Neither exceptional end
is included in the set on which continuity is required. -/
def PaperDirichlet (U : ℂ → ℝ) : Prop :=
  ContinuousOn U paperSides ∧ HarmonicOnNhd U paperQ ∧
  (∃ M : ℝ, ∀ z ∈ paperQ, |U z| ≤ M) ∧
  (∀ z ∈ paperSides, z.re = 0 → U z = 0) ∧
  (∀ z ∈ paperSides, z.re = 2 → U z = 1) ∧
  (∀ z ∈ paperSides, z.re^2 + z.im^2 = z.re → U z = 1)

theorem rec_re (z : ℂ) : (tau z).re = 2 * z.re / normSq z := by
  norm_num [tau,Complex.div_re]

theorem Q_exact : Q = paperQ := by
  ext z
  change (z.re ∈ Ioo (0:ℝ) 2 ∧ (tau z).re ∈ Ioo (0:ℝ) 2) ↔ _
  rw [rec_re]
  have sq : normSq z = z.re^2 + z.im^2 := by simp [Complex.normSq_apply, pow_two]
  constructor
  · rintro ⟨⟨hx,hx'⟩,_,ht⟩
    have hn : z ≠ 0 := fun he => by simp [he] at hx
    exact ⟨hx,hx',by linarith [(div_lt_iff₀ (normSq_pos.mpr hn)).mp ht]⟩
  · rintro ⟨hx,hx',h⟩
    have hn : z ≠ 0 := fun he => by simp [he] at hx
    have hp := normSq_pos.mpr hn
    exact ⟨⟨hx,hx'⟩,div_pos (by linarith) hp,(div_lt_iff₀ hp).mpr (by linarith)⟩

theorem walls_exact : walls = paperSides := by
  ext z
  have sq : normSq z = z.re^2 + z.im^2 := by simp [Complex.normSq_apply, pow_two]
  constructor
  · rintro ⟨hn,⟨hx,hx'⟩,_,ht⟩
    rw [rec_re] at ht
    exact ⟨hn,hx,hx',by linarith [(div_le_iff₀ (normSq_pos.mpr hn)).mp ht]⟩
  · rintro ⟨hn,hx,hx',h⟩
    have hp := normSq_pos.mpr hn
    refine ⟨hn,⟨hx,hx'⟩,?_,?_⟩
    · rw [rec_re]; exact div_nonneg (by linarith) hp.le
    · rw [rec_re]; exact (div_le_iff₀ hp).mpr (by linarith)

/-- The solution obtained from the covering satisfies the paper's hypotheses. -/
theorem DirichletData.toPaper {U : ℂ → ℝ} (h : DirichletData U) : PaperDirichlet U := by
  rw [PaperDirichlet, ← walls_exact, ← Q_exact]
  refine ⟨h.cont,h.harmonic,⟨1,?_⟩,h.axis,h.right,?_⟩
  · intro z hz
    rw [abs_of_nonneg (h.nonneg z (Q_subset hz))]
    exact h.bounded z (Q_subset hz)
  · intro z hz hs
    apply h.circle z hz
    rw [rec_re, div_eq_iff (normSq_pos.mpr hz.1).ne']
    rw [show normSq z = z.re by simpa [Complex.normSq_apply,pow_two] using hs]

private theorem compare_bounded {U V : ℂ → ℝ} (u : PaperDirichlet U) (v : PaperDirichlet V)
    (z : ℂ) (hz : z ∈ Q) : U z ≤ V z := by
  rw [PaperDirichlet, ← walls_exact, ← Q_exact] at u v
  obtain ⟨hc,hh,⟨M,hM⟩,ha,hr,hs⟩ := u
  obtain ⟨vc,vh,⟨N,hN⟩,va,vr,vs⟩ := v
  have he : ∀ w ∈ walls, w ∉ Q → U w = V w := by
    intro w hw hout
    by_cases h0 : w.re = 0
    · rw [ha w hw h0,va w hw h0]
    by_cases h2 : w.re = 2
    · rw [hr w hw h2,vr w hw h2]
    have hw' := hw
    rw [walls_exact] at hw'
    have hx : w.re^2 + w.im^2 = w.re := by
      by_contra hne
      apply hout
      rw [Q_exact]
      exact ⟨lt_of_le_of_ne hw'.2.1 (Ne.symm h0), lt_of_le_of_ne hw'.2.2.1 h2,
        lt_of_le_of_ne hw'.2.2.2 (Ne.symm hne)⟩
    exact (hs w hw hx).trans (vs w hw hx).symm
  apply sub_nonpos.mp
  apply comparison_Q (hc.sub vc) (hh.sub vh) (C := max (M+N) 0) _ _ z hz
  · intro w hw
    rw [Pi.sub_apply]
    by_cases hi : w ∈ Q
    · exact le_max_of_le_left (by linarith [(abs_le.mp (hM w hi)).2,(abs_le.mp (hN w hi)).1])
    · rw [he w hw hi,sub_self]
      exact le_max_right _ _
  · intro w hw hn
    simp [he w hw hn]

/-- Uniqueness on Q for any two bounded solutions with the stated boundary values. -/
theorem PaperDirichlet.unique_on_Q {U V : ℂ → ℝ} (u : PaperDirichlet U)
    (v : PaperDirichlet V) : EqOn U V Q :=
  fun z hz => le_antisymm (compare_bounded u v z hz) (compare_bounded v u z hz)

end Goldberg.Barrier
