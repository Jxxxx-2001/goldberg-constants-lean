import Goldberg.DerivativeBounds.CriticalIndex
import Goldberg.DerivativeBounds.CriticalFactor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! A uniform compact target for outer circles with unequal positive indices. -/
noncomputable section
namespace Goldberg
open Set Complex Metric Critical

/-- A fixed compact subset of the twice-punctured plane, independent of the competitor. -/
def anchorSet : Set ℂ :=
  {z | ‖z‖ ≤ 2 ∧ 1/2 ≤ ‖z‖ ∧ 1/2 ≤ ‖1-z‖}

theorem anchor_compact : IsCompact anchorSet := by
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id).norm))
  · exact fun _ hz => mem_closedBall_zero_iff.mpr hz.1

theorem anchor_omits : anchorSet ⊆ ({0,1}ᶜ : Set ℂ) := by
  rintro z ⟨_,ha,hb⟩ (h|h)
  · rw [h,norm_zero] at ha
    norm_num at ha
  · have e : z = 1 := h
    rw [e,sub_self,norm_zero] at hb
    norm_num at hb

variable {R : ℝ} {f : ℂ → ℂ} {m n : ℕ}

theorem indices_of_data {A B : Multiset ℂ} (h : Data f A B)
    (hr : radius f < R) (hR : R < 1) :
    HasIndex f R A.card ∧ HasIndex (swap f) R B.card := by
  obtain ⟨a,b,g,u,ha,hb,hg,hu,hf,h1⟩ := factor_data h
  have sub : sphere (0 : ℂ) R ⊆ disk := fun z hz =>
    mem_disk.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hR)
  have main {k : ℕ} {x : Fin k → ℂ} {F H : ℂ → ℂ}
      (hx : ∀ i, ‖x i‖ ≤ radius f) (hH : AnalyticOnNhd ℂ H disk) (hF : Factored F H x) :
      HasIndex F R k := by
    have hp := hasIndex_prod (s := Finset.univ) (a := x) fun i _ => (hx i).trans_lt hr
    have he := hp.mul (hasIndex_exp (hH.continuousOn.mono sub))
    rw [Finset.card_univ,Fintype.card_fin,add_zero] at he
    exact he.congr fun z hz => (hF z (mem_disk.mp (sub hz))).symm
  exact ⟨main ha hg hf,main hb hu h1⟩

private theorem touches_outer (hR : 0 < R) (hf : ContinuousOn f (sphere 0 R))
    (h1 : HasIndex (swap f) R n) (hn : 0 < n) :
    ∃ z ∈ sphere (0 : ℂ) R, 1/2 ≤ ‖f z‖ := by
  by_contra! h
  have hi : HasIndex (swap f) R 0 := by
    apply hasIndex_right (continuousOn_const.sub hf)
    intro z hz
    change 0 < (1 - f z).re
    rw [sub_re,one_re]
    linarith [h z hz,re_le_norm (f z)]
  exact hn.ne (hi.unique h1 hR)

private theorem touches_inner (hR : 0 < R) (hf : ContinuousOn f (sphere 0 R))
    (h0 : HasIndex f R m) (h1 : HasIndex (swap f) R n) (hne : m ≠ n) :
    ∃ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ 2 := by
  by_contra! h
  have nz : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0 :=
    fun z hz => norm_pos_iff.mp (by linarith [h z hz])
  have hq : HasIndex (fun z => 1 - (f z)⁻¹) R 0 := by
    apply hasIndex_right (continuousOn_const.sub (hf.inv₀ nz))
    intro z hz
    change 0 < (1 - (f z)⁻¹).re
    rw [sub_re,one_re,sub_pos]
    apply (re_le_norm _).trans_lt
    rw [norm_inv,inv_lt_one₀ (by linarith [h z hz] : 0 < ‖f z‖)]
    linarith [h z hz]
  have hm : HasIndex (fun _ => (-1:ℂ)) R 0 :=
    (hasIndex_exp (g := fun _ => Real.pi * I) continuousOn_const).congr
      (fun _ _ => exp_pi_mul_I)
  have he : HasIndex (swap f) R m := by
    have hprod := (h0.mul hq).mul hm
    simp only [add_zero] at hprod
    apply hprod.congr
    intro z hz
    rw [mul_sub,mul_one,mul_inv_cancel₀ (nz z hz),swap]
    ring
  exact hne (he.unique h1 hR)

theorem anchor_of_indices (hR : 0 < R) (hf : ContinuousOn f (sphere 0 R))
    (h0 : HasIndex f R m) (h1 : HasIndex (swap f) R n)
    (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    ∃ z ∈ sphere (0 : ℂ) R, f z ∈ anchorSet := by
  have hc := isPreconnected_sphere (E := ℂ)
    (by rw [Complex.rank_real_complex]; norm_num) 0 R
  have hg : ContinuousOn (swap f) (sphere 0 R) := continuousOn_const.sub hf
  have safe {w : ℂ} (hw : ‖w‖ = 1/2) : 1/2 ≤ ‖1-w‖ := by
    have hh := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at hh
    linarith
  obtain ⟨x,hx,hx'⟩ := touches_inner hR hf h0 h1 hne
  by_cases h : 1/2 ≤ ‖f x‖
  · by_cases hh : 1/2 ≤ ‖1-f x‖
    · exact ⟨x,hx,hx',h,hh⟩
    obtain ⟨y,hy,hy'⟩ := touches_outer hR hg (by simpa only [swap_swap] using h0 :
      HasIndex (swap (swap f)) R m) hm
    obtain ⟨z,hz,he⟩ := hc.intermediate_value hx hy hg.norm
      (show (1/2:ℝ) ∈ Icc ‖swap f x‖ ‖swap f y‖ from ⟨(not_le.mp hh).le,hy'⟩)
    have he' : ‖1-f z‖ = 1/2 := he
    have htop := norm_sub_le (1:ℂ) (1 - f z)
    have hlow := safe he'
    rw [sub_sub_cancel,norm_one] at htop
    rw [sub_sub_cancel] at hlow
    exact ⟨z,hz,by linarith,hlow,he'.ge⟩
  · obtain ⟨y,hy,hy'⟩ := touches_outer hR hf h1 hn
    obtain ⟨z,hz,he⟩ := hc.intermediate_value hx hy hf.norm
      (show (1/2:ℝ) ∈ Icc ‖f x‖ ‖f y‖ from ⟨(not_le.mp h).le,hy'⟩)
    have he' : ‖f z‖ = 1/2 := he
    exact ⟨z,hz,by linarith,he'.ge,safe he'⟩

theorem outer_anchor {A B : Multiset ℂ} (h : Data f A B)
    (hm : 0 < A.card) (hn : 0 < B.card) (hne : A.card ≠ B.card)
    (hr : radius f < R) (hR : R < 1) :
    ∃ z ∈ sphere (0 : ℂ) R, f z ∈ anchorSet := by
  obtain ⟨h0,h1⟩ := indices_of_data h hr hR
  exact anchor_of_indices ((radius_nonneg f).trans_lt hr)
    (h.holo.continuousOn.mono fun _ hz => mem_disk.mpr
      ((mem_sphere_zero_iff_norm.mp hz).trans_lt hR)) h0 h1 hm hn hne
end Goldberg
