import Goldberg.Covering.CandidateRegion

/-! Algebraic reduction and ping-pong for the two side-pairings.
An orbit hits the closed region more than once only at paired sides. -/
noncomputable section
open Set UpperHalfPlane
open BelgianChocolate.ModularLambdaRatio

namespace Goldberg.Candidate

/-- Alternating nonzero powers, with an indicated possible first side. -/
inductive Starts : Bool → Deck → Prop
  | empty (b : Bool) : Starts b 1
  | cons (b : Bool) (k : ℤ) (g : Deck) (hk : k ≠ 0) (hg : Starts (!b) g) :
      Starts b ((side b)^k * g)

theorem append_block (b : Bool) (k : ℤ) {g : Deck} (hg : ∃ d, Starts d g) :
    ∃ d, Starts d ((side b)^k * g) := by
  by_cases hk : k = 0
  · simpa only [hk,zpow_zero,one_mul] using hg
  obtain ⟨d,hd⟩ := hg
  by_cases he : d = !b
  · subst d
    exact ⟨b,.cons b k g hk hd⟩
  have : d = b := by cases b <;> cases d <;> simp_all
  subst d
  cases hd with
  | empty => exact ⟨b,.cons b k 1 hk (.empty _)⟩
  | cons _ m u _ hu =>
    rw [← mul_assoc,← zpow_add]
    by_cases h : k+m = 0
    · rw [h,zpow_zero,one_mul]
      exact ⟨!b,hu⟩
    · exact ⟨b,.cons _ _ _ h hu⟩

theorem reduced_of_mem {g : Deck} (hg : g ∈ H₂) : ∃ b, Starts b g := by
  refine Subgroup.closure_induction_left (p := fun y _ => ∃ b, Starts b y)
    ⟨true,.empty _⟩ ?_ ?_ hg
  · intro x hx y _ h
    have hs : ∃ b, side b = x := by
      rcases hx with rfl | hx
      · exact ⟨true,rfl⟩
      · exact ⟨false,Eq.symm (show x = oneCuspDeck from hx)⟩
    obtain ⟨b,rfl⟩ := hs
    simpa only [zpow_one] using append_block b 1 h
  · intro x hx y _ h
    have hs : ∃ b, side b = x := by
      rcases hx with rfl | hx
      · exact ⟨true,rfl⟩
      · exact ⟨false,Eq.symm (show x = oneCuspDeck from hx)⟩
    obtain ⟨b,rfl⟩ := hs
    simpa only [zpow_neg_one] using append_block b (-1) h

private theorem shift_weak {x W : ℝ} {k : ℤ} (hw : 0 < W)
    (hx : |x| ≤ W) (hk : k ≠ 0) : W ≤ |x + 2 * W * (k:ℝ)| := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  rcases show k ≤ -1 ∨ 1 ≤ k by omega with h | h
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast h
    exact le_trans (by nlinarith : W ≤ -(x + 2 * W * (k:ℝ))) (neg_le_abs _)
  · have h' : 1 ≤ (k:ℝ) := by exact_mod_cast h
    exact le_trans (by nlinarith : W ≤ x + 2 * W * (k:ℝ)) (le_abs_self _)

private theorem shift_sharp {x W : ℝ} {k : ℤ} (hw : 0 < W)
    (hx : |x| ≤ W) (hk : k ≠ 0) (hy : |x + 2 * W * (k:ℝ)| ≤ W) :
    (k = 1 ∧ x = -W) ∨ (k = -1 ∧ x = W) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hy
  rcases show k = 1 ∨ k = -1 ∨ k ≤ -2 ∨ 2 ≤ k by omega with h | h | h | h
  · left; refine ⟨h,?_⟩
    rw [h,Int.cast_one] at h4
    linarith
  · right; refine ⟨h,?_⟩
    rw [h,Int.cast_neg,Int.cast_one] at h3
    linarith
  · have h' : (k:ℝ) ≤ -2 := by exact_mod_cast h
    exfalso; nlinarith
  · have h' : 2 ≤ (k:ℝ) := by exact_mod_cast h
    exfalso; nlinarith

theorem Starts.eject {g : Deck} {b : Bool} (h : Starts b g) {z : ℍ} (hz : z ∈ region) :
    g = 1 ∨ width b ≤ |axis b (g • z)| := by
  induction h with
  | empty => exact Or.inl rfl
  | cons b k g hk _ ih =>
    right
    rw [mul_smul,axis_shift]
    apply shift_weak (width_pos _) _ hk
    rcases ih with he | he
    · rw [he,one_smul]
      exact hz b
    · simpa only [Bool.not_not] using (other_strict he).le

/-- A nonempty block can land back in the closed region only if it is a
single generator pairing the two sides. -/
theorem Starts.pairing {g : Deck} {b : Bool} (h : Starts b g) {z : ℍ}
    (hz : z ∈ region) (hw : g • z ∈ region) :
    g = 1 ∨ (g = side b ∧ axis b z = -width b) ∨
      (g = (side b)⁻¹ ∧ axis b z = width b) := by
  cases h with
  | empty => exact Or.inl rfl
  | cons _ k u hk hu =>
    have hle := hw b
    rw [mul_smul,axis_shift] at hle
    rcases hu.eject hz with he | he
    · subst u
      rw [one_smul] at hle
      rcases shift_sharp (width_pos b) (hz b) hk hle with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
      · exact Or.inr (Or.inl ⟨by rw [zpow_one,mul_one],hx⟩)
      · exact Or.inr (Or.inr ⟨by rw [zpow_neg_one,mul_one],hx⟩)
    · have hlt : |axis b (u • z)| < width b := by
        simpa only [Bool.not_not] using other_strict he
      rcases shift_sharp (width_pos b) hlt.le hk hle with ⟨_,hx⟩ | ⟨_,hx⟩
      · exact ((abs_lt.mp hlt).1.ne hx.symm).elim
      · exact ((abs_lt.mp hlt).2.ne hx).elim

theorem pairing {g : Deck} (hg : g ∈ H₂) {z : ℍ}
    (hz : z ∈ region) (hw : g • z ∈ region) :
    g = 1 ∨ ∃ b, (g = side b ∧ axis b z = -width b) ∨
      (g = (side b)⁻¹ ∧ axis b z = width b) := by
  obtain ⟨b,hb⟩ := reduced_of_mem hg
  rcases hb.pairing hz hw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨b,h⟩

theorem inner_unique {g : Deck} (hg : g ∈ H₂) {z : ℍ}
    (hz : z ∈ inner) (hw : g • z ∈ region) : g = 1 := by
  rcases pairing hg (inner_sub hz) hw with h | ⟨b,⟨_,hx⟩ | ⟨_,hx⟩⟩
  · exact h
  · exact ((abs_lt.mp (hz b)).1.ne hx.symm).elim
  · exact ((abs_lt.mp (hz b)).2.ne hx).elim

theorem quotient_injective : InjOn (quotientChart H₂) inner := by
  intro z hz w hw he
  obtain ⟨g,rfl⟩ := (chartCover H₂).apply_eq_iff_mem_orbit.mp he
  have hg := inner_unique g.property hw (inner_sub hz)
  change g.val • w = w
  rw [hg,one_smul]

end Goldberg.Candidate
