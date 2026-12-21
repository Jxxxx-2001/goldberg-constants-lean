import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The original competitors, with analytic multiplicity at every point of the open disk.
No boundedness, symmetry, boundary value or covering condition is imposed on competitors. -/
noncomputable section
namespace Goldberg
open Set Metric Complex
open scoped Classical ComplexConjugate

def disk : Set ℂ := ball 0 1

@[simp] theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by
  simp [disk, Metric.mem_ball]

theorem disk_open : IsOpen disk := isOpen_ball

def swap (f : ℂ → ℂ) (z : ℂ) := 1 - f z

@[simp] theorem swap_swap (f : ℂ → ℂ) : swap (swap f) = f := by
  ext1 z
  simp [swap]

theorem swap_holo {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    DifferentiableOn ℂ (swap f) disk :=
  (differentiableOn_const (1 : ℂ)).sub hf

/-- A full finite divisor of zeros on the open disk. The order is in ℕ∞,
so an infinite order of vanishing can never masquerade as multiplicity zero. -/
structure Zeros (f : ℂ → ℂ) (A : Multiset ℂ) : Prop where
  inside : ∀ z ∈ A, z ∈ disk
  order : ∀ z ∈ disk, analyticOrderAt f z = (A.count z : ℕ∞)

/-- The one-points are the zeros of 1-f. -/
structure Data (f : ℂ → ℂ) (A B : Multiset ℂ) : Prop where
  holo : DifferentiableOn ℂ f disk
  zeros : Zeros f A
  ones : Zeros (swap f) B

def Admissible (f : ℂ → ℂ) : Prop :=
  ∃ A B : Multiset ℂ, Data f A B ∧ 0 < A.card ∧ 0 < B.card ∧ A.card ≠ B.card

def marked (f : ℂ → ℂ) : Set ℂ := {z | z ∈ disk ∧ (f z = 0 ∨ f z = 1)}
def radius (f : ℂ → ℂ) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' marked f)
def radii : Set ℝ := radius '' {f | Admissible f}
def A₂ : ℝ := sInf radii

def delta (a b : ℂ) : ℝ := ‖(a - b) / (1 - conj a * b)‖
def penalty (f : ℂ → ℂ) (a b : ℂ) := radius f - (1 / 25 : ℝ) * delta a b ^ 2

def Triple (f : ℂ → ℂ) (a b s : ℂ) : Prop := Data f {a,b} {s}

def Rotated (f h : ℂ → ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z => h (u*z)) disk

def ExtremalForm (f h : ℂ → ℂ) : Prop := Rotated f h ∨ Rotated (swap f) h

variable {f g : ℂ → ℂ} {A B A' B' : Multiset ℂ} {a b z s : ℂ}

theorem Zeros.unique (h : Zeros f A) (h' : Zeros f A') : A = A' := by
  refine Multiset.ext.mpr fun z => ?_
  by_cases hz : z ∈ disk
  · exact_mod_cast (h.order z hz).symm.trans (h'.order z hz)
  rw [Multiset.count_eq_zero.mpr (fun hmem => hz (h.inside _ hmem)),
      Multiset.count_eq_zero.mpr (fun hmem => hz (h'.inside _ hmem))]

theorem Data.unique (h : Data f A B) (h' : Data f A' B') : A = A' ∧ B = B' :=
  ⟨h.zeros.unique h'.zeros, h.ones.unique h'.ones⟩

theorem Zeros.mem_iff (h : Zeros f A) (hf : DifferentiableOn ℂ f disk) :
    z ∈ A ↔ z ∈ disk ∧ f z = 0 := by
  have k (hz : z ∈ disk) : z ∈ A ↔ f z = 0 := by
    rw [← (hf.analyticAt (disk_open.mem_nhds hz)).analyticOrderAt_ne_zero, h.order z hz]
    rw [← Multiset.count_pos, Nat.pos_iff_ne_zero]
    simp only [ne_eq, Nat.cast_eq_zero]
  exact ⟨fun hz => ⟨h.inside z hz, (k (h.inside z hz)).mp hz⟩,
    fun hz => (k hz.1).mpr hz.2⟩

theorem Data.mem_zero (h : Data f A B) : z ∈ A ↔ z ∈ disk ∧ f z = 0 :=
  h.zeros.mem_iff h.holo

theorem Data.mem_one (h : Data f A B) : z ∈ B ↔ z ∈ disk ∧ f z = 1 := by
  simpa only [swap, sub_eq_zero, eq_comm (a := (1 : ℂ))] using
    (h.ones.mem_iff (z := z) (swap_holo h.holo))

theorem Data.marked_iff (h : Data f A B) : z ∈ marked f ↔ z ∈ A ∨ z ∈ B := by
  rw [h.mem_zero, h.mem_one]
  exact and_or_left

theorem Data.reverse (h : Data f A B) : Data (swap f) B A :=
  ⟨swap_holo h.holo, h.ones, by simpa using h.zeros⟩

theorem Admissible.reverse (h : Admissible f) : Admissible (swap f) := by
  obtain ⟨A,B,d,m,n,hne⟩ := h
  exact ⟨B,A,d.reverse,n,m,hne.symm⟩

@[simp] theorem marked_swap (f : ℂ → ℂ) : marked (swap f) = marked f := by
  ext z
  simp [marked, swap, sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := (1 : ℂ))]

@[simp] theorem radius_swap (f : ℂ → ℂ) : radius (swap f) = radius f := by
  simp [radius]

theorem le_radius (hz : z ∈ marked f) : ‖z‖ ≤ radius f := by
  apply le_csSup _ (mem_image_of_mem _ hz)
  exact ⟨1, by rintro _ ⟨x,hx,rfl⟩; exact (mem_disk.mp hx.1).le⟩

theorem radius_nonneg (f : ℂ → ℂ) : 0 ≤ radius f :=
  Real.sSup_nonneg (by rintro _ ⟨x,_,rfl⟩; exact norm_nonneg _)

theorem radius_le_one (h : Admissible f) : radius f ≤ 1 := by
  obtain ⟨A,B,hd,ha,_,_⟩ := h
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp ha
  refine csSup_le ⟨‖x‖, x, hd.marked_iff.mpr (.inl hx),rfl⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (mem_disk.mp hy.1).le

theorem Triple.admissible (h : Triple f a b s) : Admissible f :=
  ⟨_,_,h,by simp,by simp,by simp⟩

theorem Triple.at_a (h : Triple f a b s) : a ∈ disk ∧ f a = 0 :=
  (Data.mem_zero h).mp (by simp)
theorem Triple.at_b (h : Triple f a b s) : b ∈ disk ∧ f b = 0 :=
  (Data.mem_zero h).mp (by simp)
theorem Triple.at_s (h : Triple f a b s) : s ∈ disk ∧ f s = 1 :=
  (Data.mem_one h).mp (by simp)

theorem Triple.simple_one (h : Triple f a b s) : deriv f s ≠ 0 := by
  have ho := (Data.ones h).order s h.at_s.1
  have ho' : analyticOrderAt (swap f) s = ((1 : ℕ) : ℕ∞) := by simpa using ho
  have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    ((swap_holo (Data.holo h)).analyticAt (disk_open.mem_nhds h.at_s.1))).mp ho').2
  rw [iteratedDeriv_one, show swap f = fun z => 1 - f z from rfl, deriv_const_sub] at hn
  exact neg_ne_zero.mp hn

theorem Triple.marked (h : Triple f a b s) : z ∈ Goldberg.marked f ↔ z = a ∨ z = b ∨ z = s := by
  rw [Data.marked_iff h]
  simp [or_assoc]

theorem Triple.radius_eq (h : Triple f a b s) : radius f = max (max ‖a‖ ‖b‖) ‖s‖ := by
  apply le_antisymm
  · refine csSup_le ⟨‖s‖,s,h.marked.mpr (by simp),rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    rcases h.marked.mp hz with rfl | rfl | rfl
    · exact le_max_of_le_left (le_max_left ..)
    · exact le_max_of_le_left (le_max_right ..)
    · exact le_max_right ..
  · exact max_le (max_le (le_radius (h.marked.mpr (by simp)))
      (le_radius (h.marked.mpr (by simp)))) (le_radius (h.marked.mpr (by simp)))

theorem Triple.radius_pos (h : Triple f a b s) : 0 < radius f := by
  have has : a ≠ s := by
    intro e
    have ha := h.at_a.2
    rw [e,h.at_s.2] at ha
    exact one_ne_zero ha
  by_cases hz : a = 0
  · exact (norm_pos_iff.mpr (show s ≠ 0 from fun e => has (hz.trans e.symm))).trans_le
      (le_radius (h.marked.mpr (by simp)))
  exact (norm_pos_iff.mpr hz).trans_le (le_radius (h.marked.mpr (by simp)))

@[simp] theorem delta_self (a : ℂ) : delta a a = 0 := by simp [delta]
@[simp] theorem penalty_self (f : ℂ → ℂ) (a : ℂ) : penalty f a a = radius f := by
  simp [penalty]

end Goldberg
