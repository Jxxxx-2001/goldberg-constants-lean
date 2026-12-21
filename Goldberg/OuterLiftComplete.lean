import Goldberg.OuterLiftLocal
import Goldberg.OuterLiftMean
import Goldberg.OuterLiftSum
import Goldberg.OuterLiftProfiles
import Goldberg.OuterLiftPeripheral

/-! Unconditional elimination of both exceptional trace classes by local
harmonic comparison. No slit capacity or star-domain hypothesis is used. -/
noncomputable section
namespace Goldberg.Outer
open Words Real
set_option maxHeartbeats 800000

theorem no_fourteen {f : ℂ → ℂ} {A B : Multiset ℂ} (hd : Data f A B)
    (hn : 0 < A.card + B.card) (hm : A.card + B.card ≤ 7)
    {hf : Exterior f} {u : Runs} (hu : Realizes hf u) (ht : (runMatrix u).trace = -14) :
    False := by
  obtain ⟨L,C,H,hc⟩ := hu.chart ht
  obtain ⟨a,ls,hs,hl,he,hg⟩ := angles hd hn hm
  apply (hc.lift.mean a).not_ge
  apply circle_lower hc.lift.circum_cont hs hl he
  intro x y hx hxy hy hgap
  exact gap_integral hc.lift.circum_cont hc.lift.circum_pos hxy (by linarith)
    (hc.bound hd.holo (hg x y hx hy hgap))

theorem noFour : NoFour := by
  intro f A B hd hr ha hb w _ hu ht
  exact no_fourteen hd (by omega) (by omega) hu ht

theorem geometry : OuterGeometry := geometry_of_noFour noFour

theorem outer_trace : OuterTrace := geometry.trace

theorem three_lifts {f : ℂ → ℂ} {A B : Multiset ℂ} (hd : Data f A B)
    (hn : 0 < B.card) (hm : B.card < A.card) (hr : radius f ≤ 0.0255) :
    ∃ w ∈ fiveWords.take 3, Realizes (exterior hd.holo hr) (runs true w) ∧
      runSums (runs true w) = ((A.card:ℤ),(B.card:ℤ)) := by
  obtain ⟨w,hw,hu,hs⟩ := five_lifts hd hn hm hr
  have ht := geometry.trace hd hn hm hr
  obtain ⟨u,h,h'⟩ := ht
  have hp := small_profile hn hm h h'
  refine ⟨w,?_,hu,hs⟩
  have hb : (runSums (runs true w)).1 < 4 := by rw [hs]; dsimp; omega
  exact (show ∀ v ∈ fiveWords, (runSums (runs true v)).1 < 4 → v ∈ fiveWords.take 3
    from by decide) w hw hb

end Goldberg.Outer
