import Goldberg.Definitions.Basic

open Filter
open scoped Topology Classical
noncomputable section
namespace Goldberg.Surgery

/-- The sole inverse image within the exterior region, with no ramification. -/
structure SimpleLift (D : Set ℂ) (φ : ℂ → ℂ) (p w : ℂ) : Prop where
  mem : w ∈ D
  value : φ w = p
  unique : ∀ z ∈ D, φ z = p → w = z
  regular : deriv φ w ≠ 0

theorem SimpleLift.iff {D : Set ℂ} {φ : ℂ → ℂ} {p w z : ℂ}
    (h : SimpleLift D φ p w) (hz : z ∈ D) : φ z = p ↔ z = w :=
  ⟨fun e => (h.unique z hz e).symm, fun e => e.symm ▸ h.value⟩

private theorem lift_zeros {D : Set ℂ} {φ f g : ℂ → ℂ} {M N : Multiset ℂ}
    (hf : Zeros f M) (hf' : DifferentiableOn ℂ f disk)
    (hg : DifferentiableOn ℂ g disk) (hφ : ∀ z ∈ D, AnalyticAt ℂ φ z)
    (hin : ∀ z ∈ N, z ∈ D) (hD : D ⊆ disk) (hout : ∀ z ∈ D, φ z ∈ disk)
    (heq : ∀ z ∈ D, g =ᶠ[𝓝 z] f ∘ φ)
    (havoid : ∀ z ∈ disk, z ∉ D → g z ≠ 0)
    (hcount : ∀ z ∈ D, M.count (φ z) = N.count z)
    (hreg : ∀ z ∈ N, deriv φ z ≠ 0) : Zeros g N := by
  refine ⟨fun z hz => hD (hin z hz), ?_⟩
  intro z hz
  by_cases hn : z ∈ N
  · have hd := hin z hn
    rw [analyticOrderAt_congr (heq z hd),
      analyticOrderAt_comp_of_deriv_ne_zero (hφ z hd) (hreg z hn),
      hf.order _ (hout z hd), hcount z hd]
  rw [Multiset.count_eq_zero.mpr hn, Nat.cast_zero]
  by_contra he
  have hzero : g z = 0 :=
    (hg.analyticAt (disk_open.mem_nhds hz)).analyticOrderAt_ne_zero.mp he
  by_cases hd : z ∈ D
  · have hval : f (φ z) = 0 := (heq z hd).self_of_nhds.symm.trans hzero
    have hm := (hf.mem_iff hf').mpr ⟨hout z hd, hval⟩
    have hpos := Multiset.count_pos.mpr hm
    rw [hcount z hd, Multiset.count_eq_zero.mpr hn] at hpos
    exact (lt_irrefl _ hpos)
  exact havoid z hz hd hzero

/-- Both divisors are pulled back with their ENat orders. Repeated zeroes are
handled by multiset counts, so no assumption that a and b are distinct is used. -/
theorem triple_transfer {D : Set ℂ} {φ f g : ℂ → ℂ} {a b s A B S : ℂ}
    (hf : Triple f a b s) (hg : DifferentiableOn ℂ g disk) (hD : D ⊆ disk)
    (hout : ∀ z ∈ D, φ z ∈ disk) (hφ : ∀ z ∈ D, AnalyticAt ℂ φ z)
    (heq : ∀ z ∈ D, g =ᶠ[𝓝 z] f ∘ φ)
    (havoid : ∀ z ∈ disk, z ∉ D → g z ≠ 0 ∧ g z ≠ 1)
    (ha : SimpleLift D φ a A) (hb : SimpleLift D φ b B) (hs : SimpleLift D φ s S) :
    Triple g A B S := by
  refine ⟨hg, lift_zeros (Data.zeros hf) (Data.holo hf) hg hφ ?_ hD hout heq
      (fun z hz hn => (havoid z hz hn).1) ?_ ?_,
    lift_zeros (Data.ones hf) (swap_holo (Data.holo hf)) (swap_holo hg) hφ
      ?_ hD hout ?_ ?_ ?_ ?_⟩
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact ha.mem
    · exact hb.mem
  · intro z hz
    change Multiset.count (φ z) (a ::ₘ {b}) = Multiset.count z (A ::ₘ {B})
    simp only [Multiset.count_cons, Multiset.count_singleton, ha.iff hz, hb.iff hz]
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact ha.regular
    · exact hb.regular
  · intro z hz
    simp at hz
    exact hz.symm ▸ hs.mem
  · intro z hz
    filter_upwards [heq z hz] with w hw
    exact congrArg (fun u : ℂ => 1 - u) hw
  · intro z hz hn he
    exact (havoid z hz hn).2 (sub_eq_zero.mp he).symm
  · intro z hz
    simp only [Multiset.count_singleton, hs.iff hz]
  · intro z hz
    simp at hz
    exact hz.symm ▸ hs.regular

end Goldberg.Surgery
