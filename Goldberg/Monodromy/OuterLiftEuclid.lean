import Goldberg.Monodromy.OuterLiftWords

/-! A subtractive Euclidean algorithm in Γ(2), with the central sign allowed. -/
namespace Goldberg.Outer
open Words
open scoped MatrixGroups

private def Representable (g : SL(2,ℤ)) : Prop :=
  ∃ w : Runs, g = wordSL w ∨ g = -(wordSL w)

private theorem undo_step {g : SL(2,ℤ)} (b : Bool) (k : ℤ)
    (h : Representable (gen b ^ k * g)) : Representable g := by
  obtain ⟨w,ha⟩ := h
  refine ⟨⟨b,-k⟩ :: w,?_⟩
  change g = gen b ^ (-k) * wordSL w ∨ g = -(gen b ^ (-k) * wordSL w)
  rw [zpow_neg]
  rcases ha with he | he
  · exact Or.inl (by rw [← he,inv_mul_cancel_left])
  · exact Or.inr (by rw [← mul_neg,← he,inv_mul_cancel_left])

private theorem shear_A (g : SL(2,ℤ)) (k : ℤ) :
    (gen true ^ (-k) * g) 0 0 = g 0 0 - 2*k*g 1 0 ∧
    (gen true ^ (-k) * g) 1 0 = g 1 0 := by
  change (entries (gen true ^ (-k) * g)).a = _ ∧ (entries (gen true ^ (-k) * g)).c = _
  rw [entries_mul,entries_gen_zpow]
  simp [evalRun,powA,ZMatrix.mul,entries]
  ring

private theorem shear_B (g : SL(2,ℤ)) (k : ℤ) :
    (gen false ^ k * g) 0 0 = g 0 0 ∧
    (gen false ^ k * g) 1 0 = g 1 0 - 2*k*g 0 0 := by
  change (entries (gen false ^ k * g)).a = _ ∧ (entries (gen false ^ k * g)).c = _
  rw [entries_mul,entries_gen_zpow]
  simp [evalRun,powB,ZMatrix.mul,entries]
  ring

private theorem triangular (g : SL(2,ℤ)) (hc : g 1 0 = 0) (hb : 2 ∣ g 0 1) :
    Representable g := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hd
  obtain ⟨m,hm⟩ := hb
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · refine ⟨[⟨true,m⟩],Or.inl (entries_eq ?_)⟩
    rw [← show gen true ^ m = wordSL [⟨true,m⟩] by simp [wordSL],entries_gen_zpow]
    simp [entries,ha,hm,hc,hd,evalRun,powA]
  · refine ⟨[⟨true,-m⟩],Or.inr ?_⟩
    suffices e : -g = wordSL [⟨true,-m⟩] by rw [← e,neg_neg]
    apply entries_eq
    rw [← show gen true ^ (-m) = wordSL [⟨true,-m⟩] by simp [wordSL],entries_gen_zpow]
    change (⟨-g 0 0,-g 0 1,-g 1 0,-g 1 1⟩ : ZMatrix) = _
    simp [ha,hm,hc,hd,evalRun,powA]

theorem gamma_two_words (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma 2) :
    ∃ w : Runs, g = wordSL w ∨ g = -(wordSL w) := by
  suffices aux : ∀ n : ℕ, ∀ h : SL(2,ℤ), h ∈ CongruenceSubgroup.Gamma 2 →
      (h 0 0).natAbs + (h 1 0).natAbs = n → Representable h from aux _ g hg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hsum
    obtain ⟨ha,hb,hc,_⟩ := CongruenceSubgroup.Gamma_mem.mp hu
    have heven (x : ℤ) (h : (x : ZMod 2) = 0) : 2 ∣ x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
    by_cases hz : u 1 0 = 0
    · exact triangular u hz (heven _ hb)
    have h1 := heven _ hc
    have h2 := heven (u 0 0-1) (by push_cast;rw [ha,sub_self])
    have hp : u 0 0 % 2 ≠ u 1 0 % 2 := by omega
    have hn : u 0 0 ≠ 0 := by omega
    rcases lt_or_ge (u 1 0).natAbs (u 0 0).natAbs with h | h
    · obtain ⟨k,hk⟩ := reduce_even _ _ hz hp
      apply undo_step true (-k)
      apply ih _ _ _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (gen_mem _) _) hu) rfl
      rw [(shear_A _ _).1,(shear_A _ _).2]
      omega
    · obtain ⟨k,hk⟩ := reduce_even _ _ hn hp.symm
      apply undo_step false k
      apply ih _ _ _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (gen_mem _) _) hu) rfl
      rw [(shear_B _ _).1,(shear_B _ _).2]
      omega

end Goldberg.Outer
