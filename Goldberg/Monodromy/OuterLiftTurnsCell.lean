import Goldberg.Monodromy.OuterLiftCell

/-! One turn generates the based loops in any convex patch about either
marked point. The sign of the winding number is unrestricted. -/
noncomputable section
namespace Goldberg.Outer.Cell
open Set TwoPoint
set_option maxHeartbeats 900000

variable {a s : ℂ} {b : Bool} {B : Cell a s b} {x : markedDisk a s}

def cls (γ : Path x x) : FundamentalGroup (markedDisk a s) x := .of (.mk γ)

theorem exp_move (z : ℂ) (n : ℤ) :
    Complex.exp (z + n*period) = Complex.exp z := by
  rw [Complex.exp_add,Complex.exp_int_mul,period,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

def move (u : B.logs) (n : ℤ) : B.logs := ⟨u.val + n*period,by
  change pit a s b + Complex.exp (u.val+n*period) ∈ B.carrier
  rw [exp_move]
  exact u.property⟩

@[simp] theorem move_zero (u : B.logs) : move u 0 = u := by ext1; simp [move]
theorem move_add (u : B.logs) (n m : ℤ) : move (move u n) m = move u (n+m) := by
  ext1
  simp only [move,Int.cast_add]
  ring

def Travel (B : Cell a s b) (γ : Path x x) (u v : B.logs) : Prop :=
  ∃ p : Path u v, ∀ t, B.down (p t) = γ t

variable {γ δ : Path x x} {u v w : B.logs}

theorem Travel.trans (h : Travel B γ u v) (k : Travel B δ v w) : Travel B (γ.trans δ) u w := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.trans q,fun t => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split <;> [exact hp _;exact hq _]

theorem Travel.symm (h : Travel B γ u v) : Travel B γ.symm v u := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.symm,fun t => hp _⟩

theorem Travel.shift (h : Travel B γ u v) (n : ℤ) : Travel B γ (move u n) (move v n) := by
  obtain ⟨p,hp⟩ := h
  have hc : Continuous (fun z : B.logs => move z n) := by unfold move; fun_prop
  refine ⟨p.map hc,fun t => ?_⟩
  change B.down (move (p t) n) = _
  rw [←hp]
  apply Subtype.ext
  exact congrArg (pit a s b + ·) (exp_move _ _)

theorem Travel.eq (h : Travel B γ u v) (k : Travel B δ u v) : cls γ = cls δ := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  have hu : x = B.down u := by simpa using (hp 0).symm
  have hv : x = B.down v := by simpa using (hp 1).symm
  have hγ : γ = (p.map B.down_cont).cast hu hv :=
    Path.ext (funext fun t => (hp t).symm)
  have hδ : δ = (q.map B.down_cont).cast hu hv :=
    Path.ext (funext fun t => (hq t).symm)
  rw [hγ,hδ]
  have he := (SimplyConnectedSpace.paths_homotopic p q).map (⟨B.down,B.down_cont⟩ : C(B.logs,_))
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr (he.pathCast hu hv))

theorem Travel.in_group (h : Travel B γ u (move u 1))
    (G : Subgroup (FundamentalGroup (markedDisk a s) x)) (hg : cls γ ∈ G) (n : ℤ) :
    ∃ q : Path x x, Travel B q u (move u n) ∧ cls q ∈ G := by
  induction n using Int.induction_on with
  | zero =>
    obtain ⟨p,hp⟩ := h
    rw [move_zero]
    exact ⟨Path.refl x,⟨Path.refl u,fun _ => by simpa using hp 0⟩,G.one_mem⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨q.trans γ,?_,G.mul_mem hg he⟩
    simpa only [move_add,add_comm (1:ℤ)] using hq.trans (h.shift n)
  | pred n ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨q.trans γ.symm,?_,G.mul_mem (G.inv_mem hg) he⟩
    have hs := h.symm.shift (-(n:ℤ)-1)
    rw [move_add,show 1 + (-(n:ℤ)-1) = -(n:ℤ) by omega] at hs
    exact hq.trans hs

theorem generates (B : Cell a s b) (h : Single γ b) (hγ : range γ ⊆ B.patch)
    (G : Subgroup (FundamentalGroup (markedDisk a s) x)) (hg : cls γ ∈ G)
    (δ : Path x x) (hδ : range δ ⊆ B.patch) : cls δ ∈ G := by
  obtain ⟨l,hl,hel,hp⟩ := h
  have hm (t : unitInterval) : l t ∈ B.logs := by
    change pit a s b + Complex.exp (l t) ∈ B.carrier
    rw [hel,add_sub_cancel]
    exact hγ (mem_range_self t)
  let u : B.logs := ⟨l 0,hm 0⟩
  let p : Path u (move u 1) :=
    { toFun := fun t => ⟨l t,hm t⟩
      continuous_toFun := hl.subtype_mk _
      source' := rfl
      target' := by apply Subtype.ext; simp [move,u]; linear_combination hp }
  have ht : Travel B γ u (move u 1) := by
    refine ⟨p,fun t => Subtype.ext ?_⟩
    change pit a s b + Complex.exp (l t) = _
    rw [hel,add_sub_cancel]
  let F : C(unitInterval,ℂ) := ⟨fun t => (δ t:ℂ) - pit a s b,
    (continuous_subtype_val.comp δ.continuous).sub continuous_const⟩
  have ho : Complex.exp (l 0) = F 0 := by
    change _ = (δ 0:ℂ) - pit a s b
    rw [hel,γ.source,δ.source]
  let : ContractibleSpace unitInterval := (convex_Icc (𝕜:=ℝ) (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (𝕜:=ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨V,⟨h₀,hV⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F ho
    (fun t => sub_ne_zero.mpr (center_ne (b:=b) (δ t)))
  have hv (t : unitInterval) : pit a s b + Complex.exp (V t) = (δ t:ℂ) := by
    rw [show Complex.exp (V t) = F t from congrFun hV t]
    exact add_sub_cancel _ _
  have hv' (t : unitInterval) : V t ∈ B.logs := by
    change pit a s b + Complex.exp (V t) ∈ B.carrier
    rw [hv]
    exact hδ (mem_range_self t)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (V 1) = Complex.exp (l 0) by
      rw [ho,show Complex.exp (V 1) = F 1 from congrFun hV 1]
      simp [F])
  let r : Path u (move u n) :=
    { toFun := fun t => ⟨V t,hv' t⟩
      continuous_toFun := V.continuous.subtype_mk _
      source' := Subtype.ext h₀
      target' := Subtype.ext hn }
  have hr : Travel B δ u (move u n) := ⟨r,fun t => Subtype.ext (hv t)⟩
  obtain ⟨q,hq,hq'⟩ := ht.in_group G hg n
  exact (hr.eq hq).symm ▸ hq'

end Goldberg.Outer.Cell
