import Goldberg.CandidateRegion

/-! Every orbit of H₂ has a representative in the closed region. First
maximize height using only bottom rows actually occurring in this subgroup.
Then translate by a multiple of four. No reduction loop is trusted. -/
noncomputable section
open Set UpperHalfPlane ModularGroup
open BelgianChocolate.ModularLambdaRatio
open scoped MatrixGroups

namespace Goldberg.Candidate

private def denominator (z : ℍ) (p : Fin 2 → ℤ) := Complex.normSq ((p 0 : ℂ) * z + p 1)

attribute [local simp] UpperHalfPlane.coe_specialLinearGroup_apply

private theorem bottom (z : ℍ) (g : Deck) : ∃ p, (g • z).im = z.im / denominator z p := by
  obtain ⟨G,_,he⟩ := g.property
  refine ⟨G 1,?_⟩
  rw [Subgroup.smul_def,← he,sl2zToPSL2R_smul,ModularGroup.im_smul_eq_div_normSq]
  simp [denominator,denom]

private theorem positive {z w : ℍ} {D : ℝ} (h : w.im = z.im / D) : 0 < D := by
  have h' : 0 < z.im / D := h ▸ w.im_pos
  exact (div_pos_iff_of_pos_left z.im_pos).mp h'

theorem exists_max_height (z : ℍ) :
    ∃ g ∈ H₂, ∀ h ∈ H₂, (h • z).im ≤ (g • z).im := by
  let B := {p : Fin 2 → ℤ | ∃ g ∈ H₂, (g • z).im = z.im / denominator z p}
  have hB : B.Nonempty := by
    obtain ⟨p,hp⟩ := bottom z 1
    exact ⟨p,1,H₂.one_mem,hp⟩
  obtain ⟨p,⟨g,hg,hg'⟩,hp⟩ := Filter.Tendsto.exists_within_forall_le hB
    (ModularGroup.tendsto_normSq_coprime_pair z)
  refine ⟨g,hg,fun h hh => ?_⟩
  obtain ⟨q,hq⟩ := bottom z h
  rw [hq,hg',div_le_div_iff_of_pos_left z.im_pos (positive hq) (positive hg')]
  exact hp q ⟨h,hh,hq⟩

theorem height_after_shift (z : ℍ) (k : ℤ) : ((side true)^k • z).im = z.im := by
  rw [side_true,im_T_zpow_smul]

theorem inverse_width (z : ℍ) (hh : ∀ k : ℤ, ((side false)^k • z).im ≤ z.im) :
    |axis false z| ≤ width false := by
  let v := S • z
  have hd : ∀ k : ℤ, v.re ^ 2 ≤ (v.re + 2 * (k:ℝ))^2 := by
    intro k
    have he : (S • (T^(2*k) • v)).im ≤ (S • v).im := by
      unfold v
      rw [inv_inv,← side_false]
      exact hh k
    rw [inv_im,inv_im,im_T_zpow_smul,
      div_le_div_iff_of_pos_left v.im_pos (T^(2*k) • v).normSq_pos v.normSq_pos,
      normSq_expansion,normSq_expansion,re_T_zpow_smul,im_T_zpow_smul] at he
    push_cast at he
    linarith
  change |v.re| ≤ 1
  have h1 := hd 1
  have h2 := hd (-1)
  norm_num at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem translate_choice (z : ℍ) :
    ∃ k : ℤ, |axis true ((side true)^k • z)| ≤ width true := by
  let k := ⌊(z.re+2)/4⌋
  have h1 : (k:ℝ) ≤ (z.re+2)/4 := Int.floor_le _
  have h2 : (z.re+2)/4 < (k:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨-k,?_⟩
  rw [axis_shift,Int.cast_neg,abs_le]
  change -2 ≤ z.re + 2 * 2 * (-(k:ℝ)) ∧ z.re + 2 * 2 * (-(k:ℝ)) ≤ 2
  constructor <;> linarith

theorem exists_region_rep (z : ℍ) : ∃ g ∈ H₂, g • z ∈ region := by
  obtain ⟨g,hg,hmax⟩ := exists_max_height z
  obtain ⟨n,hn⟩ := translate_choice (g • z)
  let h := (side true)^n * g
  have hh : h ∈ H₂ := H₂.mul_mem (side_power_mem true n) hg
  refine ⟨h,hh,?_⟩
  intro b
  cases b
  · apply inverse_width
    intro k
    have hle := hmax ((side false)^k * h) (H₂.mul_mem (side_power_mem false k) hh)
    rw [mul_smul] at hle
    exact hle.trans_eq (by unfold h; rw [mul_smul,height_after_shift])
  · unfold h
    rwa [mul_smul]

theorem region_onto : MapsTo (quotientChart H₂) region univ ∧
    SurjOn (quotientChart H₂) region univ := by
  refine ⟨mapsTo_univ _ _,?_⟩
  intro p _
  obtain ⟨z,rfl⟩ := (chartCover H₂).surjective p
  obtain ⟨g,hg,h⟩ := exists_region_rep z
  exact ⟨g • z,h,(chartCover H₂).map_smul (⟨g,hg⟩ : H₂)⟩

end Goldberg.Candidate
