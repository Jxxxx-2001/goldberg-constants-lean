import Goldberg.Definitions.Basic
import Goldberg.DerivativeBounds.Critical
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Obtain the exponential factorization from a finite
list of marked points with their exact analytic orders. -/
namespace Goldberg.Critical
open Complex Filter Metric Set
open scoped ENat Topology Classical
noncomputable section

variable {f : ℂ → ℂ}

/-- A nonvanishing holomorphic function on the unit disc has a
holomorphic logarithm. Start with a continuous lift, then use the
principal logarithm of f(z)/f(x) in a neighborhood of x. -/
theorem exists_analytic_log (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hn : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = exp (g z) := by
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have hs : IsSimplyConnected (ball (0 : ℂ) 1) := by
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨g, hg, he⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_ball hf.continuousOn
    (by rintro ⟨x, hx, he⟩; exact hn x hx he)
  have hexp : ∀ z ∈ ball (0 : ℂ) 1, exp (g z) = f z := fun z hz ↦ he hz
  refine ⟨g, ?_, fun z hz ↦ (hexp z hz).symm⟩
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro x hx
  have hcx := hg.continuousAt (isOpen_ball.mem_nhds hx)
  have hci : ContinuousAt (fun z ↦ (g z - g x).im) x :=
    continuous_im.continuousAt.comp (hcx.sub continuousAt_const)
  have hnear : ∀ᶠ z in 𝓝 x, (g z - g x).im ∈ Ioo (-Real.pi) Real.pi :=
    hci.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  have hEq : (fun z ↦ log (f z / f x) + g x) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ball.mem_nhds hx, hnear] with z hz hp
    rw [← hexp z hz, ← hexp x hx, ← exp_sub, log_exp hp.1 hp.2.le, sub_add_cancel]
  have hslit : f x / f x ∈ slitPlane := by
    rw [div_self (hn x hx)]
    exact mem_slitPlane_iff.mpr (.inl (by simp))
  have hd := (((hf x hx).differentiableAt.div_const (f x)).clog hslit).add_const (g x)
  exact (hd.congr_of_eventuallyEq hEq.symm).differentiableWithinAt

/-- The monic polynomial specified by the multiset of all the zeros. -/
def zeroProduct (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (A.map (fun a ↦ z - a)).prod

@[simp] theorem zeroProduct_cons (a : ℂ) (A : Multiset ℂ) (z : ℂ) :
    zeroProduct (a ::ₘ A) z = (z - a) * zeroProduct A z := by
  simp [zeroProduct]

/-- Divide out one copy of a zero. The resulting analytic divisor
remembers every remaining copy of that zero. -/
theorem divide_zero {a : ℂ} {A : Multiset ℂ} (hf : DifferentiableOn ℂ f disk)
    (hz : Zeros f (a ::ₘ A)) :
    DifferentiableOn ℂ (dslope f a) disk ∧ Zeros (dslope f a) A ∧
      ∀ z : ℂ, (z-a) * dslope f a z = f z := by
  have hzero := ((hz.mem_iff (z := a) hf).mp (by simp)).2
  have he : ∀ z : ℂ, (z-a) * dslope f a z = f z :=
    fun z ↦ sub_smul_dslope_of_zero hzero z
  have hv := (hf.analyticOnNhd disk_open).dslope a
  refine ⟨hv.differentiableOn, ⟨fun z h ↦ hz.inside z (Multiset.mem_cons_of_mem h), ?_⟩, he⟩
  intro z hzd
  have hh := analyticOrderAt_mul (f := fun w ↦ w - a) (by fun_prop) (hv z hzd)
  rw [show (fun w ↦ w - a) * dslope f a = f from funext he, hz.order z hzd] at hh
  by_cases h : z = a
  · subst z
    rw [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one,
        analyticOrderAt_id_sub_const_self, add_comm (1 : ℕ∞)] at hh
    exact ENat.add_left_injective_of_ne_top (n := 1) (by simp) hh.symm
  · rw [Multiset.count_cons_of_ne h, analyticOrderAt_id_sub_const_of_ne h, zero_add] at hh
    exact hh.symm

theorem factor_zeros {A : Multiset ℂ} (hf : DifferentiableOn ℂ f disk)
    (hz : Zeros f A) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g disk ∧
      ∀ z ∈ disk, f z = zeroProduct A z * exp (g z) := by
  induction A using Multiset.induction_on generalizing f with
  | empty =>
    have hn : ∀ z ∈ disk, f z ≠ 0 := by
      intro z hzd h
      have := (hz.mem_iff hf).mpr ⟨hzd, h⟩
      simp at this
    obtain ⟨g, hg, he⟩ := exists_analytic_log (hf.analyticOnNhd disk_open) hn
    exact ⟨g, hg, fun z h ↦ by simpa [zeroProduct] using he z h⟩
  | cons a A ih =>
    obtain ⟨hv, hvz, he⟩ := divide_zero hf hz
    obtain ⟨g, hg, hvg⟩ := ih (f := dslope f a) hv hvz
    refine ⟨g, hg, fun z h ↦ ?_⟩
    rw [← he z, hvg z h, zeroProduct_cons, mul_assoc]

theorem enumerate (A : Multiset ℂ) :
    ∃ a : Fin A.card → ℂ, (∀ i, a i ∈ A) ∧
      ∀ z : ℂ, zeroProduct A z = ∏ i, (z - a i) := by
  induction A using Multiset.induction_on with
  | empty =>
    simp only [Multiset.card_zero]
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    intro z
    rfl
  | cons a A ih =>
    obtain ⟨t, ht, he⟩ := ih
    rw [Multiset.card_cons]
    refine ⟨Fin.cons a t, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [ht j]
    · intro z
      rw [zeroProduct_cons, he z, Fin.prod_univ_succ]
      simp

/-- Both factors of a competitor, before imposing numerical estimates. -/
theorem factor_data {A B : Multiset ℂ} (h : Data f A B) :
    ∃ (a : Fin A.card → ℂ) (b : Fin B.card → ℂ) (g u : ℂ → ℂ),
      (∀ i, ‖a i‖ ≤ radius f) ∧ (∀ i, ‖b i‖ ≤ radius f) ∧
      AnalyticOnNhd ℂ g disk ∧ AnalyticOnNhd ℂ u disk ∧
      Factored f g a ∧ Factored (swap f) u b := by
  obtain ⟨a, ha, ea⟩ := enumerate A
  obtain ⟨b, hb, eb⟩ := enumerate B
  obtain ⟨g, hg, eg⟩ := factor_zeros h.holo h.zeros
  obtain ⟨u, hu, eu⟩ := factor_zeros (swap_holo h.holo) h.ones
  refine ⟨a, b, g, u, fun i ↦ le_radius (h.marked_iff.mpr (.inl (ha i))),
    fun i ↦ le_radius (h.marked_iff.mpr (.inr (hb i))), hg, hu, ?_, ?_⟩
  · intro z hz
    rw [eg z (mem_disk.mpr hz), ea z]
  · intro z hz
    rw [eu z (mem_disk.mpr hz), eb z]

theorem factor_triple {a b s : ℂ} (h : Triple f a b s) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g disk ∧
      ∀ z : ℂ, ‖z‖ < 1 → f z = (z-a)*(z-b)*exp (g z) := by
  obtain ⟨g, hg, he⟩ := factor_zeros (Data.holo h) (Data.zeros h)
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  simpa [zeroProduct] using he z (mem_disk.mpr hz)

end
end Goldberg.Critical
