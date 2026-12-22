import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Goldberg.Chocolate.ControllerWitnessData
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace BelgianChocolate.ControlWitness

open Complex

noncomputable def evalCoeffs : List ℤ → ℂ → ℂ
  | [], _ => 0
  | a::as, z => (a:ℂ) + z * evalCoeffs as z

@[simp] theorem eval_addCoeffs (a b : List ℤ) (z : ℂ) :
    evalCoeffs (addCoeffs a b) z = evalCoeffs a z + evalCoeffs b z := by
  induction a generalizing b with
  | nil => simp [addCoeffs,evalCoeffs]
  | cons a as ih =>
    cases b with
    | nil => simp [addCoeffs,evalCoeffs]
    | cons b bs => simp only [addCoeffs,evalCoeffs,Int.cast_add,ih]; ring

@[simp] theorem eval_scaleCoeffs (k : ℤ) (a : List ℤ) (z : ℂ) :
    evalCoeffs (scaleCoeffs k a) z = (k:ℂ)*evalCoeffs a z := by
  induction a with
  | nil => simp [scaleCoeffs,evalCoeffs]
  | cons a as ih =>
    change ↑(k*a) + z*evalCoeffs (scaleCoeffs k as) z = (k:ℂ)*(_ + _)
    rw [ih,Int.cast_mul]; ring

@[simp] theorem eval_append_zero (a : List ℤ) (z : ℂ) : evalCoeffs (a++[0]) z = evalCoeffs a z := by
  induction a with
  | nil => simp [evalCoeffs]
  | cons a as ih => simp [evalCoeffs,ih]

@[simp] theorem eval_linMul (c d : ℤ) (a : List ℤ) (z : ℂ) :
    evalCoeffs (linMul c d a) z = ((c:ℂ)+(d:ℂ)*z)*evalCoeffs a z := by
  simp [linMul,evalCoeffs]; ring

private theorem schur_norm_identity (l h : ℝ) (a b : ℂ) :
    Complex.normSq ((l:ℂ)*a-(h:ℂ)*b) - Complex.normSq ((l:ℂ)*b-(h:ℂ)*a) =
      (l^2-h^2)*(Complex.normSq a - Complex.normSq b) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The certified reduction proves absence of roots on or outside the unit circle.
The induction also retains the modulus domination of the reversed polynomial. -/
theorem verifiedSchur_sound (ds a : List ℤ) (hc : verifiedSchur ds a = true) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    evalCoeffs a z ≠ 0 ∧ ‖evalCoeffs a.reverse z‖ ≤ ‖evalCoeffs a z‖ := by
  induction ds generalizing a with
  | nil =>
    have h : a.length = 1 ∧ a.headD 0 ≠ 0 := of_decide_eq_true hc
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp h.1
    simpa [evalCoeffs] using h.2
  | cons d ds ih =>
    let L := a.getLastD 0
    let H := a.headD 0
    let b := (schurNumerator a).map (fun v => v/d)
    have hh := Bool.and_eq_true_iff.mp hc
    have hs : a.length = ds.length+2 ∧ H^2 < L^2 ∧ d ≠ 0 ∧
        addCoeffs (scaleCoeffs L a) (scaleCoeffs (-H) a.reverse) = 0 :: scaleCoeffs d b ∧
        addCoeffs (scaleCoeffs L a.reverse) (scaleCoeffs (-H) a) = scaleCoeffs d b.reverse ++ [0] :=
      of_decide_eq_true hh.1
    obtain ⟨hb0,hrev⟩ := ih b hh.2
    let A := evalCoeffs a z
    let B := evalCoeffs a.reverse z
    have hU : (L:ℂ)*A-(H:ℂ)*B = z*(d:ℂ)*evalCoeffs b z := by
      have he := congrArg (fun v => evalCoeffs v z) hs.2.2.2.1
      simpa [A,B,evalCoeffs,sub_eq_add_neg,mul_assoc] using he
    have hV : (L:ℂ)*B-(H:ℂ)*A = (d:ℂ)*evalCoeffs b.reverse z := by
      have he := congrArg (fun v => evalCoeffs v z) hs.2.2.2.2
      simpa [A,B,sub_eq_add_neg] using he
    have hd : (d:ℂ) ≠ 0 := by exact_mod_cast hs.2.2.1
    have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hz
    have hU₀ : (L:ℂ)*A-(H:ℂ)*B ≠ 0 := hU ▸ mul_ne_zero (mul_ne_zero hz₀ hd) hb0
    have hn : ‖(L:ℂ)*B-(H:ℂ)*A‖ ≤ ‖(L:ℂ)*A-(H:ℂ)*B‖ := by
      rw [hU,hV,norm_mul,norm_mul,norm_mul]
      calc
        ‖(d:ℂ)‖*‖evalCoeffs b.reverse z‖ ≤ ‖(d:ℂ)‖*‖evalCoeffs b z‖ := by gcongr
        _ ≤ ‖z‖*‖(d:ℂ)‖*‖evalCoeffs b z‖ := by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hz) (norm_nonneg _)
    have hn' := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Complex.sq_norm,Complex.sq_norm] at hn'
    have hr : (0:ℝ) < (L:ℝ)^2-(H:ℝ)^2 := by exact sub_pos.mpr (by exact_mod_cast hs.2.1)
    have he := schur_norm_identity (L:ℝ) (H:ℝ) A B
    push_cast at he
    have hpos : 0 ≤ ((L:ℝ)^2-(H:ℝ)^2)*(Complex.normSq A-Complex.normSq B) := by linarith
    have hnorm := nonneg_of_mul_nonneg_right hpos hr
    rw [← Complex.sq_norm,← Complex.sq_norm] at hnorm
    have hBA : ‖B‖ ≤ ‖A‖ := by nlinarith [norm_nonneg A,norm_nonneg B]
    refine ⟨?_, hBA⟩
    change A ≠ 0
    intro hA
    have hB : B = 0 := norm_le_zero_iff.mp (by simpa [hA] using hBA)
    exact hU₀ (by simp [hA,hB])

end BelgianChocolate.ControlWitness

namespace BelgianChocolate.ControlWitness

open Complex

theorem evalRat_cast (a : List ℤ) (z : ℚ) : ((evalRat a z:ℚ):ℂ) = evalCoeffs a (z:ℂ) := by
  induction a with
  | nil => simp [evalRat,evalCoeffs]
  | cons c as ih => simp [evalRat,evalCoeffs,ih]

/-- Algebraic meaning of the cleared homogeneous transform. -/
theorem eval_homogeneous (f₀ f₁ g₀ g₁ : ℤ) (a : List ℤ) (z : ℂ) (hG : (g₀:ℂ)+(g₁:ℂ)*z ≠ 0) :
    let F := (f₀:ℂ)+(f₁:ℂ)*z
    let G := (g₀:ℂ)+(g₁:ℂ)*z
    let r := homogeneous f₀ f₁ g₀ g₁ a
    evalCoeffs r.2 z = G^a.length ∧ evalCoeffs r.1 z * G = G^a.length * evalCoeffs a (F/G) := by
  dsimp only
  let F := (f₀:ℂ)+(f₁:ℂ)*z
  let G := (g₀:ℂ)+(g₁:ℂ)*z
  induction a with
  | nil => simp [homogeneous,evalCoeffs]
  | cons c cs ih =>
    obtain ⟨hg,hp⟩ := ih
    simp only [homogeneous,eval_linMul,eval_addCoeffs,eval_scaleCoeffs,List.length_cons,evalCoeffs]
    rw [hg, pow_succ]
    constructor
    · ring
    · change ((c:ℂ) * G^cs.length + F * evalCoeffs (homogeneous f₀ f₁ g₀ g₁ cs).1 z) * G =
        G^cs.length * G * ((c:ℂ) + F/G * evalCoeffs cs (F/G))
      change evalCoeffs (homogeneous f₀ f₁ g₀ g₁ cs).1 z * G = G^cs.length * evalCoeffs cs (F/G) at hp
      calc
        _ = (c:ℂ)*G^cs.length*G + F*(evalCoeffs (homogeneous f₀ f₁ g₀ g₁ cs).1 z*G) := by ring
        _ = _ := by rw [hp]; field_simp [show G ≠ 0 from hG]

private theorem cayley_norm_ge_one {q : ℂ} (hq : 0 ≤ q.re) (hd : 1-q ≠ 0) : 1 ≤ ‖(1+q)/(1-q)‖ := by
  have hs : ‖(1:ℂ)-q‖^2 ≤ ‖(1:ℂ)+q‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,Complex.add_im,
      Complex.one_re, Complex.one_im,zero_add,zero_sub]
    nlinarith
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr hd),one_mul]
  nlinarith [norm_nonneg ((1:ℂ)-q), norm_nonneg ((1:ℂ)+q)]

/-- The certified shifted polynomial has no root in the closed half-plane
`Re s ≥ -10⁻⁹`. The prospective point mapping to infinity is checked separately. -/
theorem closed_halfPlane_nonzero (a : List ℤ) (ds : List ℤ) (hc : verifiedSchur ds (shiftedCayley a) = true)
    (hexception : evalRat a (((billion:ℚ)-1)/billion) ≠ 0)
    {s : ℂ} (hs : -(1/1000000000:ℝ) ≤ s.re) : evalCoeffs a s ≠ 0 := by
  let q : ℂ := s + 1/1000000000
  have hq : 0 ≤ q.re := by
    dsimp [q]; norm_num
    linarith
  by_cases hsing : q = 1
  · have he : s = ((((billion:ℚ)-1)/billion:ℚ):ℂ) := by
      dsimp [q] at hsing; norm_num [billion]
      linear_combination hsing
    rw [he, ← evalRat_cast]
    exact_mod_cast hexception
  have hd : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hsing)
  let w := (1+q)/(1-q)
  have hw : 1 ≤ ‖w‖ := cayley_norm_ge_one hq hd
  let G : ℂ := (billion:ℂ)+(billion:ℂ)*w
  let F : ℂ := ((-(billion+1):ℤ):ℂ)+((billion-1:ℤ):ℂ)*w
  have hGval : G = (2*(billion:ℂ))/(1-q) := by
    dsimp [G,w]
    field_simp [hd]; ring
  have hG : G ≠ 0 := hGval ▸ div_ne_zero (by norm_num [billion]) hd
  have hF : F/G = s := by
    apply (div_eq_iff hG).mpr
    dsimp [F,G,w]
    push_cast
    field_simp [hd]
    dsimp [q,billion]; ring
  have he := (eval_homogeneous (-(billion+1)) (billion-1) billion billion a w hG).2
  change evalCoeffs (shiftedCayley a) w * G = G^a.length * evalCoeffs a (F/G) at he
  rw [hF] at he
  intro hroot
  rw [hroot,mul_zero] at he
  exact (verifiedSchur_sound _ _ hc _ hw).1 ((mul_eq_zero.mp he).resolve_right hG)

end BelgianChocolate.ControlWitness

namespace BelgianChocolate.ControlWitness

open Polynomial

noncomputable def coeffPoly : List ℤ → ℚ[X]
  | [] => 0
  | a::as => C (a:ℚ) + X * coeffPoly as

@[simp] theorem coeffPoly_aeval (a : List ℤ) (s : ℂ) : aeval s (coeffPoly a) = evalCoeffs a s := by
  induction a with
  | nil => simp [coeffPoly,evalCoeffs]
  | cons a as ih => simp [coeffPoly,evalCoeffs,ih]

@[simp] theorem coeffPoly_add (a b : List ℤ) : coeffPoly (addCoeffs a b) = coeffPoly a + coeffPoly b := by
  induction a generalizing b with
  | nil => simp [addCoeffs,coeffPoly]
  | cons a as ih =>
    cases b with
    | nil => simp [addCoeffs,coeffPoly]
    | cons b bs => simp [addCoeffs,coeffPoly,ih]; ring

@[simp] theorem coeffPoly_scale (c : ℤ) (a : List ℤ) :
    coeffPoly (scaleCoeffs c a) = C (c:ℚ) * coeffPoly a := by
  induction a with
  | nil => simp [scaleCoeffs,coeffPoly]
  | cons a as ih =>
    change C ((c*a:ℤ):ℚ) + X * coeffPoly (scaleCoeffs c as) = _; simp [coeffPoly,ih]
    ring

theorem coeffPoly_closedLoop (x y : List ℤ) : coeffPoly (closedLoopNums x y) =
      (C (deltaDen:ℚ)*(X^2+1) - C ((2*deltaNum:ℤ):ℚ)*X)*coeffPoly x + C (deltaDen:ℚ)*(X^2-1)*coeffPoly y := by
  simp [closedLoopNums,coeffPoly]; ring

theorem coeffPoly_coeff (a : List ℤ) (n : ℕ) : (coeffPoly a).coeff n = ((a[n]?.getD 0 : ℤ):ℚ) := by
  induction a generalizing n with
  | nil => simp [coeffPoly]
  | cons a as ih =>
    cases n with
    | zero => simp [coeffPoly]
    | succ n =>
      rw [coeffPoly,Polynomial.coeff_add,Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n),
        Polynomial.coeff_X_mul,zero_add,ih]
      rfl

theorem coeffPoly_degree (a : List ℤ) (n : ℕ) (hl : a.length=n+1)
    (hn : a[n]?.getD 0 ≠ 0) : (coeffPoly a).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [coeffPoly_coeff,List.getElem?_eq_none (by omega : a.length ≤ m)]; simp
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeffPoly_coeff]
    exact_mod_cast hn

def witnessDelta : ℚ := deltaNum / (deltaDen:ℚ)
noncomputable def controllerX : ℚ[X] := C (1/(coefficientDenominator:ℚ)) * coeffPoly xNums
noncomputable def controllerY : ℚ[X] := C (1/(coefficientDenominator:ℚ)) * coeffPoly yNums
noncomputable def controllerZ : ℚ[X] := C (1/((deltaDen:ℚ)*coefficientDenominator)) * coeffPoly zNums

theorem controllerZ_relation : controllerZ =
    (X^2-C (2*witnessDelta)*X+1)*controllerX + (X^2-1)*controllerY := by
  rw [controllerZ,zNums,coeffPoly_closedLoop,controllerX,controllerY]
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
  norm_num [witnessDelta,deltaNum,deltaDen,coefficientDenominator]; ring

theorem controller_degrees : controllerX.natDegree=28 ∧ controllerY.natDegree=28 ∧
    controllerZ.natDegree=30 := by
  have hx := coeffPoly_degree xNums 28 x_exact_check.2.2.1 (by decide +kernel)
  have hy := coeffPoly_degree yNums 28 y_exact_check.2.2.1 (by decide +kernel)
  have hz := coeffPoly_degree zNums 30 z_exact_check.2.2.1 (by decide +kernel)
  unfold controllerX controllerY controllerZ
  rw [Polynomial.natDegree_C_mul (by norm_num [coefficientDenominator]),
    Polynomial.natDegree_C_mul (by norm_num [coefficientDenominator]),
    Polynomial.natDegree_C_mul (by norm_num [deltaDen,coefficientDenominator])]
  exact ⟨hx,hy,hz⟩

theorem controller_root_margin {s : ℂ} (hs : -(1/1000000000:ℝ) ≤ s.re) :
    aeval s controllerX ≠ 0 ∧ aeval s controllerY ≠ 0 ∧ aeval s controllerZ ≠ 0 := by
  have hx := closed_halfPlane_nonzero xNums _ x_exact_check.1 x_exact_check.2.1 hs
  have hy := closed_halfPlane_nonzero yNums _ y_exact_check.1 y_exact_check.2.1 hs
  have hz := closed_halfPlane_nonzero zNums _ z_exact_check.1 z_exact_check.2.1 hs
  simpa [controllerX,controllerY,controllerZ,coefficientDenominator,deltaDen]
    using And.intro hx (And.intro hy hz)

end BelgianChocolate.ControlWitness

namespace BelgianChocolate.ControlWitness

open Polynomial

/-- Strict Hurwitz stability for polynomials with real coefficients. -/
def StrictlyStable (p : ℝ[X]) : Prop := p ≠ 0 ∧ ∀ s : ℂ, aeval s p = 0 → s.re < 0

def Feasible (δ : ℝ) : Prop := ∃ x y : ℝ[X], StrictlyStable x ∧ StrictlyStable y ∧ y.natDegree ≤ x.natDegree ∧
    StrictlyStable ((X^2 - C (2*δ)*X + 1)*x + (X^2-1)*y)

noncomputable def toRealPoly (p : ℚ[X]) : ℝ[X] := p.map (algebraMap ℚ ℝ)

@[simp] theorem toRealPoly_aeval (p : ℚ[X]) (s : ℂ) : aeval s (toRealPoly p) = aeval s p := by
  simp [toRealPoly,Polynomial.aeval_def,Polynomial.eval₂_map,← IsScalarTower.algebraMap_eq ℚ ℝ ℂ]

private theorem stable_of_margin (p : ℚ[X]) (hp : ∀ s : ℂ, -(1/1000000000:ℝ) ≤ s.re → aeval s p ≠ 0) :
    StrictlyStable (toRealPoly p) := by
  constructor
  · intro h
    have hh := hp 0 (by norm_num)
    rw [← toRealPoly_aeval, h, map_zero] at hh; exact hh rfl
  · intro s h
    by_contra! hs
    exact hp s (by linarith) (by simpa using h)

/-- The manuscript's rational controller is feasible as a real-polynomial controller. -/
theorem witness_feasible : Feasible (98236947/100000000) := by
  refine ⟨toRealPoly controllerX,toRealPoly controllerY,
    stable_of_margin _ (fun _ h => (controller_root_margin h).1),
    stable_of_margin _ (fun _ h => (controller_root_margin h).2.1),?_,?_⟩
  · simp [toRealPoly,controller_degrees.1,controller_degrees.2.1]
  · have hz := stable_of_margin controllerZ (fun _ h => (controller_root_margin h).2.2)
    rw [controllerZ_relation] at hz; simpa [toRealPoly,witnessDelta,deltaNum,deltaDen] using hz

noncomputable def witnessT : ℝ := Real.sqrt (1763053/198236947)

theorem witnessT_spec : witnessT^2 = (1-(98236947/100000000:ℝ))/(1+98236947/100000000) ∧
    0 < witnessT ∧ witnessT < 1/10 := by
  have h : witnessT^2 = (1763053/198236947:ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 < witnessT := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by rw [h]; norm_num,hpos,?_⟩
  nlinarith

end BelgianChocolate.ControlWitness
