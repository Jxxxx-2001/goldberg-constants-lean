import Goldberg.StarEnergy.StarChannel
import Goldberg.StarEnergy.StarTent
import Goldberg.StarEnergy.StarSum
import Goldberg.Monodromy.OuterLiftSum

/-! Section 4.3. The tent trial on the logarithmic star. On each open
angular gap shrink the support first, leaving flat strips on both sides.
Only the scalar polynomial energy bound is passed to the endpoint. -/
noncomputable section
namespace Goldberg.Star
open Real Set Filter Outer Words
open scoped Topology
set_option maxHeartbeats 600000
variable {D a l r t : ℝ} {W : ℂ → ℂ} {f : ℂ → ℂ}

theorem face_top (hlr : l ≤ r) (hw : ∀ y ∈ Icc l r, Hol D W D y) :
    face D W l r D (fun _ => D) = D*((W (pt D r)).im - (W (pt D l)).im) := by
  have hX : ContinuousOn (X W D) (Icc l r) :=
    fun y hy => (derivs (hw y hy).1.deriv).2.2.1.continuousAt.continuousWithinAt
  have e : (∫ y in l..r, X W D y) = (W (pt D r)).im - (W (pt D l)).im := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y => (W (pt D y)).im)
    · rw [uIcc_of_le hlr]
      exact fun y hy => (derivs (hw y hy).1).2.2.2.2
    · exact ContinuousOn.intervalIntegrable_of_Icc hlr hX
  unfold face
  rw [← e,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr]
  intro y hy
  dsimp only
  rw [F_top (show H W D y < D from (hw y hy).2.2)]

theorem plain (hD : 0 < D) (hlr : l ≤ r) (hw : Good D W 0 D l r) :
    P D W r - P D W l ≤ D*(r-l) := by
  have h := flat hD.le hlr hw
  rw [face_top hlr (hw D (right_mem_Icc.mpr hD.le)),
    face_zero hlr (hw 0 (left_mem_Icc.mpr hD.le))] at h
  unfold P
  linarith only [h]

theorem closed_gap (ha : 0 < a) (had : a ≤ D) (hw : Good D W (-a) D (t-a) (t+a)) :
    P D W (t+a) - P D W (t-a) ≤ D*((t+a)-(t-a))-3/8*a^2 := by
  have hx := ha.le.trans had
  have hl : t-a ≤ t+a := by linarith
  have h₀ := hw.sub (show -a ≤ 0 by linarith) le_rfl le_rfl le_rfl
  have h1 := tent ha (hw.sub le_rfl had le_rfl le_rfl)
  have h2 := flat had hl (hw.sub (show -a ≤ a by linarith) le_rfl le_rfl le_rfl)
  rw [face_top hl (hw D (right_mem_Icc.mpr (by linarith)))] at h2
  have h3 := side_add ha.le had (fun x h => h₀ x h (t-a) (left_mem_Icc.mpr hl))
  have h4 := side_add ha.le had (fun x h => h₀ x h (t+a) (right_mem_Icc.mpr hl))
  unfold P
  linarith only [h1,h2,h3,h4]

theorem gap_energy (hD : π < D) (hw : Cylinder f D W) (hlr : l ≤ r)
    (hlen : r-l ≤ 2*π) (hg : Clear f l r) :
    P D W r - P D W l ≤ D*(r-l)-3/8*((r-l)/2)^2 := by
  have hpos := pi_pos.trans hD
  have hflat {x y : ℝ} (hxy : x ≤ y) :=
    plain hpos hxy (W:=W) (fun u hu v _ => hw.regular u hu v)
  rcases hlr.eq_or_lt with h|h
  · subst r; simp
  let t := (l+r)/2
  let b := (r-l)/2
  have hb : 0 < b := by unfold b; linarith
  have ht : Tendsto (fun a : ℝ => D*(r-l)-3/8*a^2) (𝓝[<] b) (𝓝 (D*(r-l)-3/8*b^2)) :=
    (show ContinuousAt (fun a : ℝ => D*(r-l)-3/8*a^2) b by fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hb] with a ha
  have hl' : l < t-a := by unfold t; linarith [show a < (r-l)/2 from ha.2]
  have hr' : t+a < r := by unfold t; linarith [show a < (r-l)/2 from ha.2]
  obtain ⟨V,hv,he⟩ := hw.patch l r t a hg ha.1 hl' hr'
  have hu := closed_gap ha.1 (by linarith) hv
  rw [P_congr hpos (fun x hx => he x hx (t+a) (right_mem_Icc.mpr (by linarith [ha.1]))),
      P_congr hpos (fun x hx => he x hx (t-a) (left_mem_Icc.mpr (by linarith [ha.1])))] at hu
  linarith only [hu,hflat hl'.le,hflat hr'.le]

def ell := -log 0.0255

theorem pi_lt_ell : π < ell := by
  have h := log_lt_log (by norm_num) (radius_test (x:=π) (by linarith [pi_lt_d2]))
  rw [log_exp] at h
  unfold ell
  linarith

/-- The unshortened energy comparison on the entire slit cylinder.
The cyclic lift supplies the lower bound directly with L = log(1/J). -/
theorem star_energy {hf : Exterior f} {u : Runs} (hu : Realizes hf u)
    (ht : (runMatrix u).trace = -14) (hd : DifferentiableOn ℂ f disk)
    {ls : List ℝ} (hs : (a :: ls).Pairwise (· ≤ ·))
    (he : ∀ t ∈ a :: ls, t ≤ a + 2*π)
    (hg : ∀ x y, a ≤ x → y ≤ a + 2*π → (∀ t ∈ ls, t ∉ Ioo x y) → Clear f x y) :
    2*π/width ≤ 2*π/ell - 3*squares a (a+2*π) ls/(8*ell^2) := by
  apply energy_limit width_pos pi_lt_ell
  intro d hD hl
  have hpos := pi_pos.trans hD
  obtain ⟨W,hc⟩ := cylinder hu ht hd hpos hl
  have bound := sum_gaps (P:=P d W) (D:=d) hs he (fun x y hx hxy hy hgap =>
    gap_energy hD hc hxy (by linarith) (hg x y hx hy hgap))
  rw [P_period hpos hc,add_sub_cancel_left] at bound
  exact bound

/-- The energy argument excludes both exceptional words. -/
theorem no_fourteen {A B : Multiset ℂ} (hd : Data f A B)
    (hn : 0 < A.card + B.card) (hm : A.card + B.card ≤ 7)
    {hf : Exterior f} {u : Runs} (hu : Realizes hf u) (ht : (runMatrix u).trace = -14) :
    False := by
  obtain ⟨a,ls,hs,hn',he,hg⟩ := angles hd hn hm
  have he' := star_energy hu ht hd.holo hs he hg
  have hx := lower_length (pi_pos.trans pi_lt_ell) width_pos hn' he'
  have h := log_lt_log (by norm_num) seven_cut
  rw [log_mul (show innerRadius 7 ≠ 0 from (exp_pos _).ne') (exp_pos _).ne',log_exp] at h
  unfold width ell at hx
  linarith

/-- The five words have trace of absolute value at most fourteen.
Both cases of equality give the star configuration just excluded. -/
theorem outer_trace : OuterTrace := by
  intro f A B hd hn hm hr
  obtain ⟨w,hw,hu,he⟩ := five_lifts hd hn hm hr
  refine ⟨runs true w,he,lt_of_le_of_ne hu.trace ?_⟩
  intro ht
  have hp : (runSums (runs true w) = (4,1) ∨ runSums (runs true w) = (4,3)) ∧
      (runMatrix (runs true w)).trace = -14 := by
    simp [fiveWords] at hw
    rcases hw with h|h|h|h|h <;> subst w <;> revert ht <;> decide
  rw [he] at hp
  simp only [Prod.mk.injEq] at hp
  exact no_fourteen hd (by omega) (by omega) hu hp.2

end Goldberg.Star
