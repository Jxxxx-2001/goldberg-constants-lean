import Goldberg.Definitions.HurwitzOrder
import Goldberg.DerivativeBounds.CriticalFactor

/-! Stability of full finite divisors and of the (2,1) class under locally
uniform convergence. Repeated roots in the limiting divisor are allowed. -/
namespace Goldberg
open Filter Set Metric
open scoped Topology ENat Classical
noncomputable section

namespace Hurwitz
open Critical

variable {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {D : ι → Multiset ℂ} {d : Multiset ℂ} {A : ι → ℂ} {a x : ℂ}

theorem product_order (d : Multiset ℂ) (z : ℂ) :
    AnalyticAt ℂ (zeroProduct d) z ∧
    analyticOrderAt (zeroProduct d) z = (d.count z : ℕ∞) := by
  induction d using Multiset.induction_on with
  | empty =>
    rw [show zeroProduct 0 = fun _ => (1 : ℂ) by ext; simp [zeroProduct]]
    have h : AnalyticAt ℂ (fun _ => (1:ℂ)) z := analyticAt_const
    exact ⟨h,by simp [h.analyticOrderAt_eq_zero.mpr one_ne_zero]⟩
  | cons c d ih =>
    rw [show zeroProduct (c ::ₘ d) = (fun w : ℂ => w-c) * zeroProduct d from
      funext (zeroProduct_cons c d)]
    have h : AnalyticAt ℂ (fun w : ℂ => w-c) z := by fun_prop
    refine ⟨h.mul ih.1,?_⟩
    rw [analyticOrderAt_mul h ih.1, ih.2]
    by_cases e : z = c
    · subst z
      rw [analyticOrderAt_id_sub_const_self, Multiset.count_cons_self,
        Nat.cast_add, Nat.cast_one, add_comm]
    · rw [analyticOrderAt_id_sub_const_of_ne e, zero_add, Multiset.count_cons_of_ne e]

/-- Move an extra factor along with the evaluation point. -/
theorem product_cons_joint
    (hA : Tendsto A l (𝓝 a)) (hD : Joint (fun i => zeroProduct (D i)) (zeroProduct d) l) :
    Joint (fun i => zeroProduct (A i ::ₘ D i)) (zeroProduct (a ::ₘ d)) l := by
  intro z hz
  simp only [zeroProduct_cons]
  exact (tendsto_snd.sub (hA.comp tendsto_fst)).mul (hD z hz)

theorem product_nil_joint (l : Filter ι) :
    Joint (fun _ => zeroProduct 0) (zeroProduct 0) l := by
  intro z _
  simp only [zeroProduct,Multiset.map_zero,Multiset.prod_zero]
  exact tendsto_const_nhds

/-- Hurwitz with multiplicities, phrased using a continuously varying monic
polynomial for the zero divisor and a single common nonzero witness. -/
theorem zeros_limit [l.NeBot]
    (hF : ∀ i, DifferentiableOn ℂ (F i) disk) (hZ : ∀ i, Zeros (F i) (D i))
    (hf : DifferentiableOn ℂ f disk) (hlim : Joint F f l)
    (hp : Joint (fun i => zeroProduct (D i)) (zeroProduct d) l)
    (hd : ∀ z ∈ d, z ∈ disk) (hx : x ∈ disk)
    (hfx : f x ≠ 0) (hpx : zeroProduct d x ≠ 0) : Zeros f d := by
  have hhol : DifferentiableOn ℂ (zeroProduct d) disk :=
    fun z _ => (product_order d z).1.differentiableAt.differentiableWithinAt
  refine ⟨hd, fun z hz => ?_⟩
  rw [← (product_order d z).2]
  apply le_antisymm
  · refine order_of_divides hhol hf hp hlim ?_ hx hfx hz
    intro i
    obtain ⟨g,hg,he⟩ := factor_zeros (hF i) (hZ i)
    refine ⟨fun w => (Complex.exp (g w))⁻¹,
      (hg.differentiableOn.cexp).inv fun _ _ => Complex.exp_ne_zero _,?_⟩
    intro w hw
    rw [he w hw,mul_comm (zeroProduct _ _),inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  · refine order_of_divides hf hhol hlim hp ?_ hx hpx hz
    intro i
    obtain ⟨g,hg,he⟩ := factor_zeros (hF i) (hZ i)
    exact ⟨fun w => Complex.exp (g w),hg.differentiableOn.cexp,
      fun w hw => (he w hw).trans (mul_comm ..)⟩

end Hurwitz

open Hurwitz

/-- Locally uniform limits of competitors in the two-zero / one-one class.
All three labelled points stay in the disk. If the zeros coalesce, their
multiplicities add. No boundary regularity is required. -/
theorem triple_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {A B S : ι → ℂ} {a b s : ℂ}
    (ht : ∀ i, Triple (F i) (A i) (B i) (S i))
    (hf : DifferentiableOn ℂ f disk) (hlim : TendstoLocallyUniformlyOn F f l disk)
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) (hS : Tendsto S l (𝓝 s))
    (ha : a ∈ disk) (hb : b ∈ disk) (hs : s ∈ disk) :
    Triple f a b s := by
  have hj := joint_of_local hf.continuousOn hlim
  have js : Joint (fun i => swap (F i)) (swap f) l := by
    intro z hz
    exact tendsto_const_nhds.sub (hj z hz)
  have ea : f a = 0 := tendsto_nhds_unique (hj.eval hA ha)
    (tendsto_const_nhds.congr fun i => (ht i).at_a.2.symm)
  have eb : f b = 0 := tendsto_nhds_unique (hj.eval hB hb)
    (tendsto_const_nhds.congr fun i => (ht i).at_b.2.symm)
  have es : f s = 1 := tendsto_nhds_unique (hj.eval hS hs)
    (tendsto_const_nhds.congr fun i => (ht i).at_s.2.symm)
  have hsa : s ≠ a := by rintro rfl; exact one_ne_zero (es.symm.trans ea)
  have hsb : s ≠ b := by rintro rfl; exact one_ne_zero (es.symm.trans eb)
  have hd : ∀ z ∈ ({a,b} : Multiset ℂ), z ∈ disk := by simp [mem_disk.mp ha,mem_disk.mp hb]
  have hd' : ∀ z ∈ ({s} : Multiset ℂ), z ∈ disk := by simp [mem_disk.mp hs]
  constructor
  · exact hf
  · refine zeros_limit (fun i => Data.holo (ht i)) (fun i => Data.zeros (ht i)) hf hj
      (product_cons_joint hA (product_cons_joint hB (product_nil_joint l))) hd hs
      (by simp [es]) ?_
    simp [Critical.zeroProduct,sub_ne_zero.mpr hsa,sub_ne_zero.mpr hsb]
  · refine zeros_limit (fun i => swap_holo (Data.holo (ht i))) (fun i => Data.ones (ht i))
      (swap_holo hf) js (product_cons_joint hS (product_nil_joint l)) hd' ha (by simp [swap,ea]) ?_
    simp [Critical.zeroProduct,sub_ne_zero.mpr hsa.symm]

end
end Goldberg
