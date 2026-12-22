import Goldberg.Covering.CandidateFillCharts

/-! At the two cusps the orders of the descended function are recovered from
the composition law. At the first cusp the half-period separates two points
having equal values, excluding local degree one. -/
noncomputable section
open Set Topology Filter
open scoped ENat
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg.CandidateFill

variable {u v H : ℂ → ℂ}

theorem cusp_analytic : AnalyticAt ℂ cuspLambda 0 := by
  have hd : DifferentiableOn ℂ cuspLambda disk := fun _ hz =>
    (cuspLambda_differentiableAt (mem_disk.mp hz)).differentiableWithinAt
  exact hd.analyticAt (disk_open.mem_nhds disk_zero)

theorem cusp_order : analyticOrderAt cuspLambda 0 = 1 :=
  cusp_analytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero cuspLambda_zero
    (by rw [cuspLambda_hasDerivAt_zero.deriv]; norm_num)

theorem cusp_order_sq : analyticOrderAt (cuspLambda ∘ (fun w : ℂ => w^2)) 0 = 2 := by
  have ha : AnalyticAt ℂ cuspLambda ((0 : ℂ)^2) := by simpa using cusp_analytic
  have hs : AnalyticAt ℂ (fun w : ℂ => w^2) 0 := by fun_prop
  rw [ha.analyticOrderAt_comp hs]
  simpa [Pi.pow_def,cusp_order] using
    (analyticOrderAt_centeredMonomial (z₀ := (0:ℂ)) (n := 2))

private theorem first_factor_of_mul_two {a b : ℕ∞} (hm : a * b = 2)
    (hn : a ≠ 1) : a = 2 := by
  have hd : a.toNat ∣ 2 :=
    ⟨b.toNat,by simpa only [ENat.toNat_mul,ENat.toNat_ofNat] using congrArg ENat.toNat hm.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · exact (hn (by simpa using h)).elim
  · simpa using h

private theorem first_factor_of_mul_one {a b : ℕ∞} (hm : a * b = 1) : a = 1 := by
  have hd : a.toNat ∣ 1 :=
    ⟨b.toNat,by simpa only [ENat.toNat_mul,ENat.toNat_one] using congrArg ENat.toNat hm.symm⟩
  simpa using Nat.eq_one_of_dvd_one hd

theorem order_left (hH : AnalyticAt ℂ H (u 0)) (ha : AnalyticAt ℂ u 0)
    (he : H ∘ u =ᶠ[𝓝 0] cuspLambda ∘ (fun w : ℂ => w^2))
    (hne : ∀ᶠ w in 𝓝[≠] (0:ℂ), u (-w) ≠ u w) :
    analyticOrderAt H (u 0) = 2 := by
  have hm := (analyticOrderAt_congr he).trans cusp_order_sq
  rw [hH.analyticOrderAt_comp ha] at hm
  refine first_factor_of_mul_two hm ?_
  intro ho
  have hd : deriv H (u 0) ≠ 0 := by
    have ho' : analyticOrderAt H (u 0) = ((1:ℕ) : ℕ∞) := by simpa using ho
    simpa only [iteratedDeriv_one] using
      ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hH).mp ho').2
  obtain ⟨V,hV,hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hH).mpr hd
  have hneg : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).neg
  have hv : ∀ᶠ w in 𝓝 (0:ℂ), u w ∈ V := ha.continuousAt.tendsto hV
  have ev : ∀ᶠ w in 𝓝 (0:ℂ), u (-w) = u w := by
    filter_upwards [hneg.eventually hv,hv,hneg.eventually he,he] with w h₁ h₂ h₃ h₄
    apply hi h₁ h₂
    change H (u (-w)) = cuspLambda ((-w)^2) at h₃
    rw [neg_sq] at h₃
    exact h₃.trans h₄.symm
  obtain ⟨w,h₁,h₂⟩ := (hne.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact h₁ h₂

theorem order_right (hH : AnalyticAt ℂ (swap H) (v 0)) (ha : AnalyticAt ℂ v 0)
    (he : swap H ∘ v =ᶠ[𝓝 0] cuspLambda) :
    analyticOrderAt (swap H) (v 0) = 1 := by
  have hm := (analyticOrderAt_congr he).trans cusp_order
  rw [hH.analyticOrderAt_comp ha] at hm
  exact first_factor_of_mul_one hm

end Goldberg.CandidateFill
