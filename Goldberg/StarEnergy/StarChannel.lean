import Mathlib.Analysis.Calculus.Deriv.Shift
import Goldberg.StarEnergy.StarField
import Goldberg.Monodromy.OuterLiftChart
import Goldberg.Monodromy.OuterLiftExtend

/-! A degree-one cyclic coordinate on the outer cylinder, continued
through each open gap of the radial star. Work on a strictly interior
cylinder, so every integration is on a compact subset of a chart. -/
noncomputable section
namespace Goldberg.Star
open Real Set Filter Outer Words UpperHalfPlane
open scoped Topology
set_option maxHeartbeats 900000

def width := -log (innerRadius 7)

theorem width_pos : 0 < width := by
  unfold width innerRadius
  rw [log_exp,neg_neg]
  exact div_pos (by positivity) (Real.arcosh_pos (by norm_num))

structure Cylinder (f : ℂ → ℂ) (D : ℝ) (W : ℂ → ℂ) : Prop where
  regular : ∀ x ∈ Icc 0 D, ∀ y, Hol D W x y
  shift : ∀ z : ℂ, z.re ∈ Icc 0 D →
    ∀ᶠ u in 𝓝 z, W (u + period) = W u + (D/width:ℝ)*period
  patch : ∀ l r t a : ℝ, Clear f l r → 0 < a → l < t-a → t+a < r →
    ∃ V, Good D V (-a) D (t-a) (t+a) ∧
      ∀ x ∈ Icc 0 D, ∀ y ∈ Icc (t-a) (t+a), V =ᶠ[𝓝 (pt x y)] W

theorem cylinder {f : ℂ → ℂ} {hf : Exterior f} {u : Runs} (hu : Realizes hf u)
    (ht : (runMatrix u).trace = -14) (hd : DifferentiableOn ℂ f disk)
    {D : ℝ} (hD : 0 < D) (hl : D < -log 0.0255) :
    ∃ W, Cylinder f D W := by
  have hg : halfTrace (wordSL u) = 7 := by
    unfold halfTrace tr
    rw [wordSL_trace,ht]
    norm_num
  obtain ⟨C,hC,hm,hs⟩ := chart_exists hg
  obtain ⟨M,hM,he⟩ := hu
  let b := (log 0.0255 - D)/2
  let T (z : ℂ) := (b:ℂ) + z
  have hT : Continuous T := by unfold T; fun_prop
  have ts (z : ℂ) (hz : z.re ∈ Icc 0 D) : T z ∈ strip := by
    rw [strip_char]
    simp only [T,b,Complex.add_re,Complex.ofReal_re]
    constructor <;> linarith [hz.1,hz.2]
  let k := D/width
  let Z (U : ℂ → ℂ) (z : ℂ) := (k:ℂ) * (C (U (T z)) + (width:ℂ))
  have hk : 0 < k := div_pos hD width_pos
  have ok {S : Set ℂ} (ho : IsOpen S) (U : ℂ → ℂ)
      (hdU : ∀ z ∈ S, DifferentiableAt ℂ U z) (hpU : ∀ z ∈ S, 0 < (U z).im)
      {x y : ℝ} (hz : T (pt x y) ∈ S) : Hol D (Z U) x y := by
    have hc := hm _ (hpU _ hz)
    have h₁ := log_lt_log (show 0 < innerRadius 7 from exp_pos _) hc.1
    rw [Complex.norm_exp,log_exp] at h₁
    have h₂ := hc.2
    rw [Complex.norm_exp,exp_lt_one_iff] at h₂
    constructor
    · apply DifferentiableOn.analyticAt (s:=T ⁻¹' S) _ ((ho.preimage hT).mem_nhds hz)
      intro z hz'
      have ht' : DifferentiableAt ℂ T z := by unfold T; fun_prop
      exact (((((hC _ (hpU _ hz')).comp _ (hdU _ hz')).comp z ht').add_const
        (width:ℂ)).const_mul (k:ℂ)).differentiableWithinAt
    · simp only [Z,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]
      have ew : k*width = D := div_mul_cancel₀ D width_pos.ne'
      constructor
      · exact mul_pos hk (by unfold width; linarith)
      · rw [mul_add,ew]; linarith [mul_neg_of_pos_of_neg hk h₂]
  have hp (z : ℂ) (hz : z ∈ strip) : 0 < (complexLift M z).im := by
    rw [complexLift_apply M ⟨z,hz⟩]
    exact (M _).im_pos
  refine ⟨Z (complexLift M),?_,?_,?_⟩
  · intro x hx y
    exact ok strip_open _ (hf.holomorphic hM) hp (ts _ (by simpa using hx))
  · intro z hz
    filter_upwards [(strip_open.preimage hT).mem_nhds (ts z hz)] with w hw
    let v : strip := ⟨T w,hw⟩
    have heq : T (w+period) = (shift v).val := by
      change (b:ℂ)+(w+period) = ((b:ℂ)+w)+period
      ring
    unfold Z
    rw [heq,complexLift_apply,complexLift_apply M v,he,hs]
    unfold k
    ring
  · intro l r t a hgap ha h₁ h₂
    have tb (x y : ℝ) (hx : x ≤ D) (hy : y ∈ Icc (t-a) (t+a)) : T (pt x y) ∈ band l r := by
      simp only [band,mem_ofPred,T,b,Complex.add_re,Complex.add_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_add,pt_re,pt_im]
      exact ⟨by linarith,by linarith [hy.1],by linarith [hy.2]⟩
    let w : strip := ⟨T (pt 0 t),ts _ (by simp [hD.le])⟩
    obtain ⟨U,hU,hpU,hu'⟩ := extend hM hd hgap (w:=w) (tb 0 t hD.le (by constructor <;> linarith))
    refine ⟨Z U,fun x hx y hy => ok (band_open _ _) U hU hpU (tb _ _ hx.2 hy),?_⟩
    intro x hx y hy
    filter_upwards [(strip_open.preimage hT).mem_nhds (ts (pt x y) (by simpa using hx)),
      ((band_open l r).preimage hT).mem_nhds (tb x y hx.2 hy)] with z hz hz'
    let v : strip := ⟨T z,hz⟩
    unfold Z
    rw [hu' v hz',complexLift_apply M v]

/-- The boundary flux primitive. The vertical side has constant test
value D, so its flux is D times an increment of the harmonic conjugate. -/
def P (D : ℝ) (W : ℂ → ℂ) (y : ℝ) :=
  D*(W (pt D y)).im + side D W 0 D y id

variable {D : ℝ} {W V : ℂ → ℂ} {f : ℂ → ℂ}

theorem P_congr (hD : 0 < D) {y : ℝ}
    (he : ∀ x ∈ Icc 0 D, V =ᶠ[𝓝 (pt x y)] W) : P D V y = P D W y := by
  unfold P side
  rw [(he D (right_mem_Icc.mpr hD.le)).eq_of_nhds]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hD.le]
  intro x hx
  dsimp only [H,Y]
  rw [(he x hx).eq_of_nhds,(he x hx).deriv_eq]

theorem P_period (hD : 0 < D) (hw : Cylinder f D W) (y : ℝ) :
    P D W (y+2*π) - P D W y = D*(D/width*(2*π)) := by
  have eq (x : ℝ) : pt x (y+2*π) = pt x y + period := by
    unfold pt period
    push_cast
    ring
  have val (x : ℝ) (hx : x ∈ Icc 0 D) :
      W (pt x (y+2*π)) = W (pt x y) + (D/width:ℝ)*period := by
    rw [eq]
    exact (hw.shift (pt x y) (by simpa using hx)).self_of_nhds
  have ds : side D W 0 D (y+2*π) id = side D W 0 D y id := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hD.le]
    intro x hx
    have hshift : (fun u => W (u + period)) =ᶠ[𝓝 (pt x y)]
        (fun u => W u + (D/width:ℝ)*period) := hw.shift _ (by simpa using hx)
    have hd' := hshift.deriv_eq
    rw [deriv_comp_add_const,deriv_add_const] at hd'
    dsimp only [H,Y]
    rw [val x hx, eq,hd']
    simp [period,Complex.mul_re,Complex.mul_im]
  unfold P
  rw [ds,val D (right_mem_Icc.mpr hD.le)]
  simp [period,Complex.mul_re,Complex.mul_im]
  ring

end Goldberg.Star
