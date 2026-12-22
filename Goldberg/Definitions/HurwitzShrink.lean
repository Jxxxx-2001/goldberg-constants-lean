import Goldberg.Monodromy.OuterLiftPetal

/-! Radial contraction of a meridian while retaining its base point by
the trace of its contraction homotopy. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint
set_option maxHeartbeats 700000

variable {a s : ℂ} {x : markedDisk a s} {b : Bool} {γ : Path x x}

private theorem shrink {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1)
    (hm : ∀ (t : unitInterval) (k : ℝ), 0 < k → k ≤ 1 →
      pit a s b + k • ((γ t : ℂ) - pit a s b) ∈ markedDisk a s) :
    ∃ (y : markedDisk a s) (tail : Path x y) (δ : Path y y),
      (∀ t, (δ t : ℂ) = pit a s b + k • ((γ t : ℂ) - pit a s b)) ∧
      γ.Homotopic ((tail.trans δ).trans tail.symm) := by
  let X := ↥(Set.range γ)
  let x' : X := ⟨x,0,γ.source⟩
  let p : Path x' x' :=
    { toFun := fun t => ⟨γ t,t,rfl⟩
      continuous_toFun := γ.continuous.subtype_mk (fun t => ⟨t,rfl⟩)
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let f : C(X,markedDisk a s) := ⟨Subtype.val,continuous_subtype_val⟩
  let h (t : unitInterval) : ℝ := 1 - (t:ℝ) * (1 - k)
  have hpos (t : unitInterval) : 0 < h t := by
    unfold h
    nlinarith [t.property.2]
  have hle (t : unitInterval) : h t ≤ 1 :=
    sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr hk'))
  let H : unitInterval × X → markedDisk a s := fun z =>
    ⟨pit a s b + h z.1 • ((z.2.val:ℂ) - pit a s b),by
      obtain ⟨u,hu⟩ := z.2.property
      rw [← hu]
      exact hm u _ (hpos z.1) (hle z.1)⟩
  have hH : Continuous H := by
    have hh : Continuous h := by unfold h; fun_prop
    unfold H
    apply Continuous.subtype_mk
    exact (continuous_const.add ((hh.comp continuous_fst).smul
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).sub
        continuous_const)))
  let g : C(X,markedDisk a s) :=
    ⟨fun w => H (1,w),hH.comp (continuous_const.prodMk continuous_id)⟩
  let F : f.Homotopy g :=
    { toFun := H
      continuous_toFun := hH
      map_zero_left := fun w => Subtype.ext (by simp [H,h,f])
      map_one_left := fun _ => rfl }
  let tail := F.evalAt x'
  let δ := p.map g.continuous
  refine ⟨g x',tail,δ,?_,?_⟩
  · intro t
    change pit a s b + h 1 • ((γ t:ℂ) - pit a s b) = _
    simp [h]
  · have he : (γ.trans tail).Homotopic (tail.trans δ) :=
      Path.Homotopic.map_trans_evalAt F p
    exact ((((he.symm.hcomp (Path.Homotopic.refl tail.symm)).trans
      (Path.Homotopic.trans_assoc _ _ _)).trans
      ((Path.Homotopic.refl γ).hcomp (Path.Homotopic.trans_symm tail))).trans
      (Path.Homotopic.trans_refl γ)).symm

theorem sourceCusp_of_single (hg : Single γ b)
    (hm : ∀ (t : unitInterval) (k : ℝ), 0 < k → k ≤ 1 →
      pit a s b + k • ((γ t : ℂ) - pit a s b) ∈ markedDisk a s) :
    SourceCusp b (.of (.mk γ)) := by
  intro r hr
  let k : ℝ := min 1 (r/4)
  have hk : 0 < k := lt_min zero_lt_one (by positivity)
  have hk' : k ≤ 1 := min_le_left _ _
  obtain ⟨y,tail,δ,hδ,he⟩ := shrink hk hk' hm
  refine ⟨y,tail,δ,?_,?_,congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr he)⟩
  · intro t
    have h1 := mem_disk.mp (γ t).property.1
    have hh := mem_disk.mp (hm t (1/2) (by norm_num) (by norm_num)).1
    have hbound : ‖(γ t:ℂ) - pit a s b‖ < 4 := by
      have ht := norm_sub_le (γ t:ℂ) (pit a s b + (1/2:ℝ) • ((γ t:ℂ) - pit a s b))
      rw [show (γ t:ℂ) - (pit a s b + (1/2:ℝ) • ((γ t:ℂ) - pit a s b)) =
        (1/2:ℝ) • ((γ t:ℂ) - pit a s b) by rw [Complex.real_smul]; push_cast; ring,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at ht
      linarith
    rw [hδ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hbound hk) (by
      have : k ≤ r/4 := min_le_right _ _
      linarith)
  · obtain ⟨l,hl,hex,hinc⟩ := hg
    refine ⟨fun t => (Real.log k : ℂ) + l t,continuous_const.add hl,?_,?_⟩
    · intro t
      rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hk,hex,hδ,add_sub_cancel_left,
        Complex.real_smul]
    · rw [add_sub_add_left_eq_sub,hinc]

end Goldberg.Outer
