import Goldberg.DerivativeBounds.CriticalReduce
import Goldberg.Monodromy.WordsFree

/-! The strict trace estimate includes the separate exclusion of |trace| = 14. -/
namespace Goldberg
open Words

def OuterTrace : Prop :=
  ∀ {f : ℂ → ℂ} {A B : Multiset ℂ}, Data f A B →
    0 < B.card → B.card < A.card → radius f ≤ 0.0255 →
      ∃ w : Runs, runSums w = ((A.card : ℤ), (B.card : ℤ)) ∧ (runMatrix w).trace.natAbs < 14

def BoundsThree : Prop :=
  ∀ {f : ℂ → ℂ} {A B : Multiset ℂ}, Data f A B → A.card = 3 →
    0 < B.card → B.card < 3 → radius f ≤ 0.0255 → Critical.ThreeBounds f B.card

theorem small_profile {m n : ℕ} (hn : 0 < n) (hm : n < m)
    {w : Runs} (hs : runSums w = ((m : ℤ),(n : ℤ))) (ht : (runMatrix w).trace.natAbs < 14) :
    (m = 2 ∧ n = 1) ∨ m = 3 := by
  obtain ⟨v,hv,he⟩ := classified_runs_below_fourteen
    (show (runSums w).1 > (runSums w).2 by rw [hs]; dsimp; omega)
    (show 0 < (runSums w).2 by rw [hs]; dsimp; omega) ht
  have h : ∀ u ∈ fiveWords.take 3, runSums (runs true u) = (2,1) ∨
      runSums (runs true u) = (3,1) ∨ runSums (runs true u) = (3,2) := by decide
  have H := h v hv
  rw [← he.invariants.2,hs] at H
  simp only [Prod.mk.injEq] at H
  omega

theorem small_triple (hw : OuterTrace) (hb : BoundsThree)
    {f : ℂ → ℂ} {A B : Multiset ℂ} (hd : Data f A B) (hn : 0 < B.card)
    (hm : B.card < A.card) (hr : radius f ≤ 0.0255) :
    ∃ a b s, Triple f a b s := by
  obtain ⟨w,hs,ht⟩ := hw hd hn hm hr
  rcases small_profile hn hm hs ht with ⟨h2,h1⟩ | h3
  · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp h2
    obtain ⟨s,rfl⟩ := Multiset.card_eq_one.mp h1
    exact ⟨a,b,s,hd⟩
  · have hn' : B.card < 3 := hm.trans_eq h3
    exact (Critical.exclude_three_data hd h3 hn hn' hr (hb hd h3 hn hn' hr)).elim
end Goldberg
