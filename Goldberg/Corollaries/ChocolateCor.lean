import Goldberg.MainTheorem
import Goldberg.Chocolate.BelgianChocolateThreshold

/-! Corollary 2.3. The critical parameter is given by the balanced slit formula. -/
noncomputable section
namespace Goldberg
open Complex Set BelgianChocolate
open BelgianChocolate.CandidateReflection BelgianChocolate.HarmonicComparison
open BelgianChocolate.NormalizationCenter BelgianChocolate.SlitBoundaryGeometry
open BelgianChocolate.SlitHarmonicMeasure BelgianChocolate.SlitSquareRoot
open BelgianChocolate.SourceDiskPaths
open scoped Classical

def balancedSlit : ℝ := Classical.choose existsUnique_balanced_slit.exists

def tStar : ℝ := Real.tan (Real.pi * lowerMass balancedSlit / 4)

theorem disk_threshold :
    DiskFeasibleParameters = Ico tStar 1 ∧ tStar ∈ DiskFeasibleParameters := by
  have hα : IsBalanced balancedSlit := Classical.choose_spec existsUnique_balanced_slit.exists
  obtain ⟨t, ht, Φ, hbij, hΦ, hP, hmass, _⟩ :=
    exists_candidate_of_balanced_slit hα.1.1 hα.1.2 (centeredChart_spec hα.1) hα.2
  obtain ⟨fs, hmarked, hreal, hrep, _⟩ :=
    exists_marked_realization_of_comparisonCandidate ht.1 ht.2 hα.1.1 hΦ
      hbij.injOn hbij.mapsTo hP
  have htExact : Real.pi * lowerMass balancedSlit / 4 = Real.arctan t := by
    change lowerMass balancedSlit = _ at hmass
    rw [hmass]
    field_simp [Real.pi_ne_zero]
  rw [tStar, htExact, Real.tan_arctan]
  exact ⟨(disk_threshold_of_certified_witness ht.1 ht.2 hΦ hmarked hreal hrep).2.2.1,
    ht.1,ht.2,fs,hmarked,hreal⟩

private theorem simple {g : ℂ → ℂ} {z d : ℂ} (hg : DifferentiableOn ℂ g disk)
    (hz : z ∈ disk) (hv : g z = 0) (hd : HasDerivAt g d z) (hne : d ≠ 0) :
    analyticOrderAt g z = 1 :=
  (hg.analyticAt (disk_open.mem_nhds hz)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hv
    (hd.deriv.trans_ne hne)

private theorem strict_of_marked {t : ℝ} (hp : 0 < t) (ht : t < 1) {f : ℂ → ℂ}
    (hf : MarkedCompetitor t f) : A₂ < t := by
  let a := (t : ℂ) * I
  let b := -(t : ℂ) * I
  have na : ‖a‖ = t := by simp [a, abs_of_pos hp]
  have nb : ‖b‖ = t := by simp [b, abs_of_pos hp]
  have ha : a ∈ disk := mem_disk.mpr (na.trans_lt ht)
  have hb : b ∈ disk := mem_disk.mpr (nb.trans_lt ht)
  have hab : a ≠ b := by
    intro e
    have hh := congrArg Complex.im e
    simp [a,b] at hh
    linarith
  have h0 : (0 : ℂ) ∈ disk := by simp
  have away {z : ℂ} (hz : z ∈ disk) (hz0 : z ≠ 0) (hza : z ≠ a) (hzb : z ≠ b) :
      f z ≠ 0 ∧ f z ≠ 1 := by
    simpa using hf.avoids (show z ∈ sourceDisk t from ⟨mem_disk.mp hz,hz0,hza,hzb⟩)
  have hd : Data f {0} {a,b} := by
    refine ⟨hf.holomorphic, ⟨by simp, ?_⟩, ⟨?_, ?_⟩⟩
    · intro z hz
      by_cases e : z = 0
      · subst z
        obtain ⟨d,hd,hn⟩ := hf.zero_simple
        simpa using simple hf.holomorphic h0 hf.zero_value hd hn
      have hn : f z ≠ 0 := by
        by_cases hza : z = a
        · exact (hza ▸ (show f a ≠ 0 from hf.plus_value.trans_ne one_ne_zero) : f z ≠ 0)
        by_cases hzb : z = b
        · exact (hzb ▸ (show f b ≠ 0 from hf.minus_value.trans_ne one_ne_zero) : f z ≠ 0)
        exact (away hz e hza hzb).1
      rw [analyticOrderAt_eq_zero.mpr (.inr hn)]
      simp [e]
    · intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    · intro z hz
      have hs := swap_holo (f := f) hf.holomorphic
      by_cases hza : z = a
      · subst z
        obtain ⟨d,hd,hn⟩ := hf.plus_simple
        have he : swap f a = 0 := sub_eq_zero.mpr hf.plus_value.symm
        simpa [Multiset.count_cons,hab,Ne.symm hab] using
          simple hs ha he (hd.const_sub 1) (neg_ne_zero.mpr hn)
      by_cases hzb : z = b
      · subst z
        obtain ⟨d,hd,hn⟩ := hf.minus_simple
        have he : swap f b = 0 := sub_eq_zero.mpr hf.minus_value.symm
        simpa [Multiset.count_cons,hab,Ne.symm hab] using
          simple hs hb he (hd.const_sub 1) (neg_ne_zero.mpr hn)
      have hn : f z ≠ 1 := by
        by_cases ez : z = 0
        · rw [ez,hf.zero_value]; exact zero_ne_one
        exact (away hz ez hza hzb).2
      rw [analyticOrderAt_eq_zero.mpr (.inr (show swap f z ≠ 0 from sub_ne_zero.mpr hn.symm))]
      simp [hza,hzb]
  have hx : Triple (swap f) a b 0 := hd.reverse
  have hr : radius (swap f) = t := by
    rw [hx.radius_eq,na,nb,norm_zero,max_self,max_eq_left hp.le]
  exact lt_of_le_of_ne ((Direct.lower hx.admissible).trans_eq hr)
    (fun he => hab (Direct.coalescence hx (hr.trans he.symm)))

/-- Corollary 2.3. The Belgian chocolate disk threshold strictly exceeds A₂. -/
theorem corollary_2_3 : A₂ < tStar := by
  obtain ⟨hp,ht,f,hf,_⟩ := disk_threshold.2
  exact strict_of_marked hp ht hf

end Goldberg
