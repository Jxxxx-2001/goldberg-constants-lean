import Goldberg.Attainment
import Goldberg.Double
import Goldberg.MinVariation
import Goldberg.SurgeryMotion
import Goldberg.CriticalReduce
/-! The full minimization argument, with its analytic inputs made explicit. -/
noncomputable section
namespace Goldberg
open Set
variable {μ : ℝ} {f h : ℂ → ℂ} {a b s : ℂ}

def BoundsSplit : Prop :=
  ∀ {f : ℂ → ℂ} {a b s : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    Critical.SplitBound f a b

def LocalSurgery : Prop :=
  ∀ {f : ℂ → ℂ} {a b s c : ℂ}, Triple f a b s → a ≠ b → radius f ≤ 0.0255 →
    ‖c‖ < radius f → deriv f c = 0 → c ≠ a → c ≠ b → c ≠ s →
      ∀ d, ∃ D φ, Surgery.Deformation f c d D φ

theorem coalesce (hb : BoundsSplit) (hv : LocalSurgery)
    (ht : Triple f a b s) (hr : radius f ≤ 0.0255) (hm : Minimizes f a b) : a = b := by
  by_contra hab
  obtain ⟨c,hc,hf,ha,hb',hs,hi⟩ := Critical.split_data ht hab hr (hb ht hab hr)
  apply split_impossible ht hm hr hc hi
  intro d
  obtain ⟨D,φ,hφ⟩ := hv ht hab hr hc hf ha hb' hs d
  exact hφ.triple ht

theorem penalty_bound (hc : Canonical μ h) (hu : μ < 0.0253)
    (hi : Inclusion hc) (hb : BoundsSplit) (hv : LocalSurgery) (hl : IsClosed locus) :
    ∀ {g : ℂ → ℂ} {x y z : ℂ}, Triple g x y z → μ ≤ penalty g x y := by
  obtain ⟨f,a,b,s,ht,hr,hm⟩ := minimum_exists hc hu hl
  have he := coalesce hb hv ht hr hm
  subst b
  intro g x y z hg
  have hh := hm g x y z hg
  rw [penalty_self] at hh
  exact (double_rigidity hc hi ht hr).1.trans hh

theorem quantitative (hc : Canonical μ h) (hu : μ < 0.0253)
    (hi : Inclusion hc) (hb : BoundsSplit) (hv : LocalSurgery) (hl : IsClosed locus)
    (ht : Triple f a b s) :
    μ + (1/25 : ℝ) * delta a b ^ 2 ≤ radius f ∧
    (a ≠ b → μ + (1/25 : ℝ) * delta a b ^ 2 < radius f) := by
  have hp := penalty_bound hc hu hi hb hv hl ht
  refine ⟨le_sub_iff_add_le.mp hp, ?_⟩
  intro hab
  by_contra! hle
  have hq : penalty f a b ≤ μ := sub_le_iff_le_add.mpr hle
  have hm : Minimizes f a b := fun _ _ _ _ hg =>
    hq.trans (penalty_bound hc hu hi hb hv hl hg)
  exact hab (coalesce hb hv ht (ht.localize (hq.trans hu.le)).le hm)

theorem triple_rigidity (hc : Canonical μ h) (hu : μ < 0.0253)
    (hi : Inclusion hc) (hb : BoundsSplit) (hv : LocalSurgery) (hl : IsClosed locus)
    (ht : Triple f a b s) :
    μ ≤ radius f ∧ (radius f = μ → Rotated f h) := by
  have hp := penalty_bound hc hu hi hb hv hl ht
  refine ⟨hp.trans (penalty_le f a b), ?_⟩
  intro he
  have hr : radius f ≤ 0.0255 := by linarith
  have hm : Minimizes f a b := fun _ _ _ _ hg =>
    (penalty_le f a b).trans (he.le.trans (penalty_bound hc hu hi hb hv hl hg))
  have heq := coalesce hb hv ht hr hm
  subst b
  exact (double_rigidity hc hi ht hr).2 he
end Goldberg
