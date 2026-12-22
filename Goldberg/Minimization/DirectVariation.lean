import Goldberg.Variation.MinVariation

/-! Section 7.3. First variation of the radius itself. The two complex
identities use a single separating functional on all four real directions. -/
noncomputable section
namespace Goldberg.Direct
open Geometry Filter
open scoped Topology ComplexConjugate

private theorem real_mul_re (t : ℝ) (z : ℂ) : ((t:ℂ) * z).re = t * z.re := by
  simp [Complex.mul_re]

private theorem V_add (p c : ℂ) (d e : ℂ × ℂ) : V p c (d+e) = V p c d + V p c e := by
  change V p c (d.1+e.1, d.2+e.2) = _
  simp only [V, map_add]
  ring

private theorem V_smul (p c : ℂ) (t : ℝ) (d : ℂ × ℂ) : V p c (t • d) = (t : ℂ) * V p c d := by
  change V p c (t • d.1, t • d.2) = _
  simp only [V, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- Logarithmic radial speed on the active circle. -/
def speed (p c : ℂ) : (ℂ × ℂ) →ₗ[ℝ] ℝ where
  toFun d := -(V p c d / p).re
  map_add' d e := by simp only [V_add, add_div, Complex.add_re, neg_add]
  map_smul' t d := by
    simp only [V_smul, mul_div_assoc, real_mul_re, RingHom.id_apply, smul_eq_mul, mul_neg]

variable {a b s c p : ℂ} {u v w r : ℝ}

private theorem active_scale {p v : ℂ} (hp : p ≠ 0) :
    (conj p * (-v)).re = - (v / p).re * ‖p‖ ^ 2 := by
  have hh : conj p * (-v) = -(v/p) * (p * conj p) := by
    rw [← mul_assoc, neg_mul, div_mul_cancel₀ _ hp]
    ring
  rw [hh, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]

private theorem inward {P : ℝ → ℂ} {d : ℂ × ℂ}
    (hr : 0 < r) (hp : ‖p‖ ≤ r) (hP : P 0 = p) (hd : HasDerivAt P (-V p c d) 0)
    (hv : ‖p‖ = r → speed p c d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖P t‖ < r := by
  rcases hp.eq_or_lt with he | hl
  · have hn : p ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr : 0 < ‖p‖)
    have hsq := norm_sq_curve hd
    rw [hP,active_scale hn,he] at hsq
    have hneg : 2 * (-(V p c d / p).re * r ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (hv he) (by positivity))
    filter_upwards [right_decrease hsq hneg] with t ht
    rw [hP,he] at ht
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp ht
  · exact (hd.continuousAt.norm.eventually (gt_mem_nhds (show ‖P 0‖ < r by rwa [hP]))).filter_mono
      nhdsWithin_le_nhds

/-- No admissible radius lies below the infimum. -/
theorem lower {f : ℂ → ℂ} (hf : Admissible f) : A₂ ≤ radius f := by
  have hb : BddBelow radii := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact radius_nonneg _
  exact csInf_le hb (show radius f ∈ radii from ⟨f,hf,rfl⟩)

theorem no_descent {f : ℂ → ℂ} (h : Triple f a b s) (hm : radius f = A₂)
    (motion : Motions a b s c) :
    ¬ ∃ d : ℂ × ℂ, (‖a‖ = radius f → speed a c d < 0) ∧
      (‖b‖ = radius f → speed b c d < 0) ∧ (‖s‖ = radius f → speed s c d < 0) := by
  rintro ⟨d,ha,hb,hs⟩
  obtain ⟨A,B,S,hA,hB,hS,da,db,ds,hnear⟩ := motion d
  have h1 : ‖a‖ ≤ radius f := le_radius (h.marked.mpr (by simp))
  have h2 : ‖b‖ ≤ radius f := le_radius (h.marked.mpr (by simp))
  have h3 : ‖s‖ ≤ radius f := le_radius (h.marked.mpr (by simp))
  have hAt := inward h.radius_pos h1 hA da ha
  have hBt := inward h.radius_pos h2 hB db hb
  have hSt := inward h.radius_pos h3 hS ds hs
  obtain ⟨t,⟨g,hg⟩,hA',hB',hS'⟩ := (hnear.and (hAt.and (hBt.and hSt))).exists
  have hh : radius g < radius f := by
    rw [hg.radius_eq]
    exact max_lt (max_lt hA' hB') hS'
  exact (lower hg.admissible).not_gt (hh.trans_eq hm)

private theorem beta_radial (hc : ‖c‖ < r) (hp : ‖p‖ = r) (β : ℂ) :
    (V p c (β,0) / p).re = (1/r^2-1) * (conj β*p).re := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith [norm_nonneg c])
  have h : V p c (β,0) / p = β/p - conj β*p := by
    simp only [V, map_zero, zero_mul, zero_div, add_zero, sub_zero]
    field_simp
  rw [h, Complex.sub_re, Complex.div_re, Complex.normSq_eq_norm_sq, hp,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- With vanishing weights inactive marks need no regularity condition. -/
private theorem weighted_beta_radial (hc : ‖c‖ < r) (hu : 0 ≤ u)
    (hp : 0 < u → ‖p‖ = r) (β : ℂ) :
    u * (V p c (β,0) / p).re = (1/r^2-1) * (conj β*((u:ℂ)*p)).re := by
  rcases hu.eq_or_lt with he | he
  · simp [← he]
  rw [beta_radial hc (hp he), mul_left_comm (conj β), real_mul_re]
  ring

private theorem phase_radial (hc : ‖c‖ < r) (hp : ‖p‖ = r) (A : ℂ) :
    (V p c (0,A) / p).re = (A * pole p c).re := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith [norm_nonneg c])
  have h : V p c (0,A) / p =
      A * (1/(p*(p-c))) - conj (A * ((conj p)^2 / (1-conj p*c))) := by
    simp only [V, map_zero, zero_mul, zero_sub, neg_zero, zero_add, map_mul, map_div₀,
      map_pow, map_sub, map_one, starRingEnd_self_apply]
    rw [mul_comm p (conj c)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show p^3 = p^2*p by ring]
    calc
      _ = A * (p-c)⁻¹ * p⁻¹ -
          conj A * p^2 * (1-conj c*p)⁻¹ * (p*p⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp0]; ring
  rw [h, Complex.sub_re, Complex.conj_re, pole, mul_sub A, Complex.sub_re]

private theorem weighted_phase_radial (hc : ‖c‖ < r) (hu : 0 ≤ u)
    (hp : 0 < u → ‖p‖ = r) (A : ℂ) :
    u * (V p c (0,A) / p).re = (A*((u:ℂ)*pole p c)).re := by
  rcases hu.eq_or_lt with he | he
  · simp [← he]
  rw [phase_radial hc (hp he), mul_left_comm A, real_mul_re]

/-- The beta and pole directions yield exact complex identities, including Q = 0. -/
theorem balance (hr : r ≤ 0.0255) (hc : ‖c‖ < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 < u → ‖a‖ = r) (hb : 0 < v → ‖b‖ = r) (hs : 0 < w → ‖s‖ = r)
    (hvel : ∀ d, u * speed a c d + v * speed b c d + w * speed s c d = 0) :
    (u:ℂ)*a + (v:ℂ)*b + (w:ℂ)*s = 0 ∧ Q a b s c u v w = 0 := by
  have hz (d : ℂ × ℂ) : u * (V a c d / a).re + v * (V b c d / b).re +
      w * (V s c d / s).re = 0 := by
    specialize hvel d
    simp only [speed, LinearMap.coe_mk, AddHom.coe_mk, mul_neg] at hvel
    linarith
  constructor
  · let M := (u : ℂ)*a + (v : ℂ)*b + (w : ℂ)*s
    have he := hz (M,0)
    rw [weighted_beta_radial hc hu ha, weighted_beta_radial hc hv hb,
      weighted_beta_radial hc hw hs, ← mul_add, ← mul_add, ← Complex.add_re,
      ← Complex.add_re, ← mul_add, ← mul_add] at he
    change (1/r^2-1) * (conj M * M).re = 0 at he
    rw [mul_comm (conj M), Complex.mul_conj, Complex.ofReal_re] at he
    have hr0 := (norm_nonneg _).trans_lt hc
    have ht : 0 < 1/r^2-1 := by
      rw [sub_pos, lt_div_iff₀ (by positivity : 0 < r^2)]
      linarith [pow_le_pow_left₀ hr0.le hr 2]
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht.ne')
  · let q := Q a b s c u v w
    have he := hz (0,conj q)
    rw [weighted_phase_radial hc hu ha, weighted_phase_radial hc hv hb,
      weighted_phase_radial hc hw hs, ← Complex.add_re, ← Complex.add_re,
      ← mul_add, ← mul_add] at he
    change (conj q * q).re = 0 at he
    rw [mul_comm (conj q), Complex.mul_conj, Complex.ofReal_re] at he
    exact Complex.normSq_eq_zero.mp he

end Goldberg.Direct
