import Goldberg.Monodromy.OuterLiftPetal

/-! Reduce the peripheral product to topology of the source disk only. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus
open scoped Topology
set_option maxHeartbeats 800000

variable {f : ℂ → ℂ} {a s : ℂ}

def circleBase (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255) (w : strip) :
    markedDisk a s := by
  have hw : ‖Complex.exp w‖ ∈ Ioo 0.0255 1 := w.property
  refine ⟨Complex.exp w,mem_disk.mpr hw.2,fun he => hw.1.not_ge ?_⟩
  rcases he with h|h
  · change Complex.exp w = a at h
    rwa [h]
  · change Complex.exp w = s at h
    rwa [h]

def outsideCircle (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255) (w : strip) :
    Path (circleBase ha hs w) (circleBase ha hs w) where
  toFun t := circleBase ha hs (vertical w t)
  continuous_toFun := (Complex.continuous_exp.comp
    (continuous_subtype_val.comp (vertical w).continuous)).subtype_mk _
  source' := by simp
  target' := by
    simp only [vertical_one]
    apply Subtype.ext
    exact Complex.exp_periodic w

/-- The two source classes are meridians whose product is the actual outer circle. -/
def SourcePeripheral : Prop :=
  ∀ {a s : ℂ}, a ≠ s → ∀ (ha : ‖a‖ ≤ 0.0255) (hs : ‖s‖ ≤ 0.0255),
    ∃ (w : strip) (u v : FundamentalGroup (markedDisk a s) (circleBase ha hs w)),
      SourceCusp true u ∧ SourceCusp false v ∧
      (∀ γ, γ ∈ Subgroup.closure ({u,v} : Set (FundamentalGroup (markedDisk a s) _))) ∧
      v * u = .of (.mk (outsideCircle ha hs w))

theorem generated_image {G K : Type*} [Group G] [Group K] (p : G →* K)
    {u v : G} (hg : ∀ γ, γ ∈ Subgroup.closure ({u,v} : Set G)) :
    p.range ≤ Subgroup.closure ({p u,p v} : Set K) := by
  have h : Subgroup.closure ({u,v} : Set G) ≤
      (Subgroup.closure ({p u,p v} : Set K)).comap p := by
    apply (Subgroup.closure_le _).mpr
    intro γ hγ
    rcases hγ with rfl|hγ
    · exact Subgroup.subset_closure (show p γ ∈ ({p γ,p v} : Set K) from Or.inl rfl)
    · obtain rfl : γ = v := hγ
      exact Subgroup.subset_closure (show p γ ∈ ({p u,p γ} : Set K) from Or.inr rfl)
  rintro _ ⟨γ,rfl⟩
  exact h (hg γ)

theorem product_of_source (ht : TargetPower) (h : SourcePeripheral) : PeripheralProduct := by
  intro f a s hf hr
  have ha := (le_radius (hf.marked.mpr (.inl (rfl : a = a)))).trans hr
  have hs := (le_radius (hf.marked.mpr (.inr (.inr (rfl : s = s))))).trans hr
  have hn : a ≠ s := by
    intro e
    have hz := hf.at_a.2
    rw [e,hf.at_s.2] at hz
    exact one_ne_zero hz
  obtain ⟨w,u,v,hu,hv,hg,he⟩ := h hn ha hs
  obtain ⟨α,hα,ea⟩ := hu.image ht hf
  obtain ⟨β,hβ,eb⟩ := hv.image ht hf
  let p := FundamentalGroup.map hf.puncturedMap (circleBase ha hs w)
  change p u = classOf α ^ 2 at ea
  change p v = classOf β ^ 1 at eb
  rw [pow_one] at eb
  have hm := generated_image p hg
  rw [ea,eb] at hm
  refine ⟨w,α,β,hα,hβ,hm,?_⟩
  have hq : p v * p u = p (.of (.mk (outsideCircle ha hs w))) := by
    exact (p.map_mul v u).symm.trans (congrArg p he)
  rw [ea,eb] at hq
  exact hq

end Goldberg.Outer
