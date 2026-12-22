import Goldberg.Monodromy.OuterLiftPeripheral

/-! Homotopy of small loops from their logarithmic increments. -/
noncomputable section
open Set
open BelgianChocolate.ModularLambdaRatio
namespace Goldberg.Outer.LogLoop
open TwoPoint

abbrev L := {z : ℂ // z.re < 0}
abbrev T : ℂ := 2 * Real.pi * Complex.I

def coord (B : Bool) (z : Omega) : ℂ := if B then (z:ℂ) else 1 - (z:ℂ)
def proj (B : Bool) (u : L) : Omega :=
  let z := Complex.exp u.val
  have h : z ≠ 0 := Complex.exp_ne_zero _
  have h' : z ≠ 1 := by
    have hn : ‖z‖ < 1 := by rw [Complex.norm_exp,Real.exp_lt_one_iff]; exact u.property
    intro e
    simp [e] at hn
  ⟨if B then z else 1-z,by cases B <;> simp [h,h',sub_eq_zero,Ne.symm h']⟩

theorem proj_cont (B : Bool) : Continuous (proj B) := by
  cases B <;> unfold proj <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem proj_eq {B : Bool} {z : Omega} {u : L} (he : Complex.exp u.val = coord B z) :
    proj B u = z := by
  apply Subtype.ext
  cases B <;> simp [proj,he,coord]

def move (u : L) (n : ℕ) : L := ⟨u.val + n*T,by simpa [T,Complex.mul_re] using u.property⟩

@[simp] theorem move_zero (u : L) : move u 0 = u := by ext1; simp [move]
@[simp] theorem move_add (u : L) (n m : ℕ) : move (move u n) m = move u (n+m) := by
  ext1
  simp only [move,Nat.cast_add]
  ring

theorem proj_move (B : Bool) (u : L) (n : ℕ) : proj B (move u n) = proj B u := by
  apply Subtype.ext
  simp [proj,move,T,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I]

def Realizes (B : Bool) {a b : Omega} (γ : Path a b) (u v : L) : Prop :=
  ∃ p : Path u v, ∀ t, proj B (p t) = γ t

variable {B : Bool} {a b c : Omega} {γ : Path a b} {δ : Path b c} {u v w : L}

theorem Realizes.trans (h : Realizes B γ u v) (k : Realizes B δ v w) :
    Realizes B (γ.trans δ) u w := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.trans q,fun t => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split <;> [exact hp _;exact hq _]

theorem Realizes.symm (h : Realizes B γ u v) : Realizes B γ.symm v u := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.symm,fun t => hp _⟩

theorem Realizes.shift (h : Realizes B γ u v) (n : ℕ) :
    Realizes B γ (move u n) (move v n) := by
  obtain ⟨p,hp⟩ := h
  have hc : Continuous (fun z => move z n) := by unfold move; fun_prop
  refine ⟨p.map hc,fun t => ?_⟩
  exact (proj_move B (p t) n).trans (hp t)

local instance : ContractibleSpace L :=
  (convex_halfSpace_re_lt 0).contractibleSpace ⟨-1,by simp⟩

theorem bridge (ha : proj B u = a) (hb : proj B v = b) :
    ∃ p : Path a b, Realizes B p u v := by
  subst a b
  let p := PathConnectedSpace.somePath u v
  exact ⟨p.map (proj_cont B),p,fun _ => rfl⟩

theorem Realizes.hom {η : Path a b} (h : Realizes B γ u v) (k : Realizes B η u v) :
    γ.Homotopic η := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  have ha : proj B u = a := by simpa using hp 0
  have hb : proj B v = b := by simpa using hp 1
  subst a b
  rw [show γ = p.map (proj_cont B) from Path.ext (funext fun t => (hp t).symm),
    show η = q.map (proj_cont B) from Path.ext (funext fun t => (hq t).symm)]
  exact (SimplyConnectedSpace.paths_homotopic p q).map ⟨proj B,proj_cont B⟩

theorem class_eq {γ η : Path a a} (h : γ.Homotopic η) : classOf γ = classOf η :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)

theorem class_tail (tail : Path a b) (p : Path b b) :
    classOf ((tail.trans p).trans tail.symm) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm (classOf p) := by
  change _ = classOf (tail.symm.symm.trans (p.trans tail.symm))
  rw [Path.symm_symm]
  exact class_eq (Path.Homotopic.trans_assoc _ _ _)

theorem Realizes.power {p : Path a a} (h : Realizes B p u (move u 1)) (n : ℕ) :
    ∃ q : Path a a, Realizes B q u (move u n) ∧ classOf q = classOf p ^ n := by
  induction n with
  | zero =>
    obtain ⟨q,hq⟩ := h
    rw [move_zero,pow_zero]
    exact ⟨Path.refl a,⟨Path.refl u,fun _ => by simpa using hq 0⟩,rfl⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨q.trans p,?_,?_⟩
    · simpa only [move_add,add_comm 1 n] using hq.trans (h.shift n)
    · rw [pow_succ',← he]
      rfl

end Goldberg.Outer.LogLoop
