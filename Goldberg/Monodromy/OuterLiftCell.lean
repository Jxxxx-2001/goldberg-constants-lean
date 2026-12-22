import Goldberg.Monodromy.OuterLiftPetal
import Goldberg.Monodromy.OuterLiftUnion

/-! The logarithmic preimage of a convex neighborhood of one puncture is
contractible by horizontal motion to a left half plane. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint Metric
open scoped unitInterval
set_option maxHeartbeats 900000

structure Cell (a s : ℂ) (b : Bool) where
  carrier : Set ℂ
  op : IsOpen carrier
  convex : Convex ℝ carrier
  center : pit a s b ∈ carrier
  inside : ∀ z ∈ carrier, z ≠ pit a s b → z ∈ markedDisk a s

namespace Cell
variable {a s : ℂ} {b : Bool} (B : Cell a s b)

def patch : Set (markedDisk a s) := {z | (z:ℂ) ∈ B.carrier}
def logs : Set ℂ := {z | pit a s b + Complex.exp z ∈ B.carrier}

theorem radial {z : ℂ} (hz : z ∈ B.carrier) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    pit a s b + r • (z - pit a s b) ∈ B.carrier := by
  have h := B.convex B.center hz (sub_nonneg.mpr hr') hr (sub_add_cancel 1 r)
  rw [sub_smul,one_smul] at h
  convert h using 1
  rw [smul_sub]
  abel

theorem lower {z : ℂ} (hz : z ∈ B.logs) {d : ℝ} (hd : d ≤ 0) :
    z + (d : ℂ) ∈ B.logs := by
  change pit a s b + Complex.exp (z + (d:ℂ)) ∈ B.carrier
  rw [Complex.exp_add,←Complex.ofReal_exp,mul_comm,←Complex.real_smul]
  have h := B.radial (z:=pit a s b + Complex.exp z) hz (Real.exp_pos d).le
    (Real.exp_le_one_iff.mpr hd)
  rwa [add_sub_cancel_left] at h

theorem left : ∃ R : ℝ, ∀ z : ℂ, z.re ≤ R → z ∈ B.logs := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp B.op _ B.center
  refine ⟨Real.log r - 1,fun z hz => hs ?_⟩
  rw [mem_ball_iff_norm,add_sub_cancel_left,Complex.norm_exp,←Real.lt_log_iff_exp_lt hr]
  linarith

instance contract : ContractibleSpace B.logs := by
  obtain ⟨R,hR⟩ := B.left
  let S := {z : ℂ | z.re ≤ R}
  let : ContractibleSpace S := (convex_halfSpace_re_le R).contractibleSpace ⟨(R:ℂ),by simp⟩
  let d (z : B.logs) := min 0 (R - z.val.re)
  have hd : Continuous d := by unfold d; fun_prop
  let g : C(B.logs,S) := ⟨fun z => ⟨z.val + (d z : ℂ),by
    change (z.val + (d z : ℂ)).re ≤ R
    rw [Complex.add_re,Complex.ofReal_re]
    linarith [show d z ≤ R - z.val.re from min_le_right _ _]⟩,
    by fun_prop⟩
  let i : C(S,B.logs) := ⟨fun z => ⟨z,hR z z.property⟩,by fun_prop⟩
  let H : (ContinuousMap.id B.logs).Homotopy (i.comp g) :=
    { toFun := fun u => ⟨u.2.val + (↑(u.1.val*d u.2):ℂ), B.lower u.2.property
        (mul_nonpos_of_nonneg_of_nonpos u.1.property.1 (min_le_left _ _))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by apply Subtype.ext; simp
      map_one_left := fun z => by apply Subtype.ext; simp [i,g] }
  obtain ⟨z,hz⟩ := ((id_nullhomotopic S).comp_left g).comp_right i
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨z,ContinuousMap.Homotopic.trans ⟨H⟩ hz⟩

theorem center_ne (z : markedDisk a s) : (z:ℂ) ≠ pit a s b := by
  intro e
  apply z.property.2
  cases b
  · exact Or.inr e
  · exact Or.inl e

def down (z : B.logs) : markedDisk a s :=
  ⟨pit a s b + Complex.exp z, B.inside _ z.property
    (by simp [Complex.exp_ne_zero])⟩

theorem down_cont : Continuous B.down := by unfold down; fun_prop

end Cell
end Goldberg.Outer
