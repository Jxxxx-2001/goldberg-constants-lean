import Goldberg.Reduction

/-! The entire canonical orbit consists of competitors. Equality on the
open disk suffices to transport both finite divisors with multiplicity. -/
noncomputable section
namespace Goldberg
open Set Filter
open scoped Topology Classical

variable {f h : ℂ → ℂ} {u : ℂ} {A B : Multiset ℂ} {μ : ℝ}

private theorem rotate_disk (hu : ‖u‖ = 1) : MapsTo (fun z => u*z) disk disk := by
  intro z hz
  simpa [norm_mul,hu] using (mem_disk.mp hz)

theorem Zeros.rotate (hA : Zeros h A) (hu : ‖u‖ = 1)
    (he : EqOn f (fun z => h (u*z)) disk) :
    Zeros f (A.map fun w => u⁻¹*w) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hj : Function.Injective (fun w : ℂ => u⁻¹*w) :=
    fun _ _ hab => mul_left_cancel₀ (inv_ne_zero hn) hab
  constructor
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    exact rotate_disk (u := u⁻¹) (by rw [norm_inv,hu,inv_one]) (hA.inside _ hw)
  · intro z hz
    have heq : f =ᶠ[𝓝 z] h ∘ (fun w => u*w) :=
      eventually_of_mem (disk_open.mem_nhds hz) (fun _ hmem => he hmem)
    have hg : AnalyticAt ℂ (fun w => u*w) z := analyticAt_const.mul analyticAt_id
    have hd : deriv (fun w => u*w) z ≠ 0 := by
      rw [((hasDerivAt_id' z).const_mul u).deriv,mul_one]
      exact hn
    have hm := Multiset.count_map_eq_count' _ A hj (u*z)
    rw [inv_mul_cancel_left₀ hn] at hm
    rw [analyticOrderAt_congr heq,analyticOrderAt_comp_of_deriv_ne_zero hg hd,hm]
    exact hA.order _ (rotate_disk hu hz)

theorem Data.rotate (hd : Data h A B) (hu : ‖u‖ = 1)
    (he : EqOn f (fun z => h (u*z)) disk) :
    Data f (A.map fun w => u⁻¹*w) (B.map fun w => u⁻¹*w) := by
  refine ⟨?_,hd.zeros.rotate hu he,hd.ones.rotate hu ?_⟩
  · exact (hd.holo.comp (differentiableOn_const u |>.mul differentiableOn_id)
      (rotate_disk hu)).congr he
  · intro z hz
    exact congrArg (fun w : ℂ => 1-w) (he hz)

theorem Rotated.admissible (he : Rotated f h) (ha : Admissible h) : Admissible f := by
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨A,B,hd,hA,hB,hne⟩ := ha
  exact ⟨_,_,hd.rotate hu he,by simpa using hA,by simpa using hB,by simpa using hne⟩

theorem ExtremalForm.admissible (he : ExtremalForm f h) (hc : Canonical μ h) :
    Admissible f := by
  rcases he with he|he
  · exact he.admissible hc.admissible
  · simpa only [swap_swap] using (he.admissible hc.admissible).reverse

theorem Conclusion.extremal_iff (H : Conclusion μ h) (f : ℂ → ℂ) :
    Admissible f ∧ radius f = A₂ ↔ ExtremalForm f h := by
  rw [H.value]
  exact ⟨fun ⟨hf,he⟩ => (H.equality f hf).2.mp he,
    fun he => ⟨he.admissible H.canonical,he.radius.trans H.canonical.radius_eq⟩⟩

end Goldberg
