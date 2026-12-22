import Goldberg.Variation.SurgeryTraceData
import Goldberg.Variation.SurgeryOuterJoint
import Goldberg.Definitions.Main

/-! Construction of the seam model from annular traces and ordinary
normalized substitution. The forcing term, all readout identities,
the derivative at the identity trace and the single negative mode
are derived here. -/
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Goldberg.Surgery

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℂ} {ρ r R : ℝ} {f : ℂ → ℂ}

theorem TraceSpace.model (T : TraceSpace E c ρ r) (hs : T.Substitutions f)
    (hp : 0 < ρ) (hρ : ρ < r) (hr : r < R) (hR : ‖c‖ + R < 1)
    (hf : DifferentiableOn ℂ f disk) (hc : deriv f c = 0)
    (hav : ∀ w ∈ closedBall c R, f w ∉ ({0,1} : Set ℂ))
    (hd : ∀ w ∈ closedBall c R, w ≠ c → deriv f w ≠ 0)
    (d : ℂ × ℂ) : Nonempty (SeamModel E f c d) := by
  have hreg := overlap_deriv hp hr hd
  have hg := forcing_holo hf c d.2
  obtain ⟨F,hF,hf'⟩ := hs f hf
  obtain ⟨G,hG,hg'⟩ := hs (forcing f c d.2) hg.differentiableOn
  have hsub : closedBall c R ⊆ disk := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    exact mem_disk.mpr (by linarith [norm_le_norm_sub_add w c])
  refine ⟨{
    ρ := ρ
    r := r
    R := R
    hp := hp
    hρ := hρ
    hr := hr
    hR := hR
    avoids := hav
    g := forcing f c d.2
    cont := hg.continuousOn.mono hsub
    z := T.z
    B := T.B d.1
    I := T.I
    O := T.O
    jump := T.jump
    F := F
    G := G
    holoF := hF
    holoG := hG
    normF := T.deriv_id hf hreg hF hf'
    inside := T.inside
    outside := T.outside
    coeff := fun v n => T.coeff n v
    summable := T.summable
    coeff_le := T.coeff_le
    one_mode := T.one_mode hc hp hreg d.2 hg'
    out_formula := T.series
    in_bound := fun w hw => T.bound w (closedBall_subset_ball hρ hw)
    analytic := fun v _ hv p hz => outside_analytic (A := T.coeff) (O := T.outside)
      hp (hρ.trans hr) hR hav T.summable T.coeff_le T.series d.1 (G T.z) hv hz
    eval := T.eval f
    readout := ?_ }⟩
  have hi := forcing_readout hr hR hf d (G T.z) T.bound T.holo
  have hFI := trace_readout d.1 (G T.z) T.coord (T.field d.1) T.readI hf'
  have hGI := trace_readout d.1 (G T.z) T.coord (T.field d.1) T.readI hg'
  have hFO := trace_readout d.1 (G T.z) T.coord (T.field d.1) T.readO hf'
  filter_upwards [hi,hFI,hGI,hFO] with x hx hfi hgi hfo
  exact ⟨outside_readout (coeff := fun v n => T.coeff n v) (O := T.outside)
      hp (by linarith : ‖c‖ + ρ < 1) T.summable T.series d.1 (G T.z) x,
    hx,fun w hw => ⟨hfi w hw,hgi w hw,hfo w hw⟩⟩

/-- Remaining functional analytic input on an arbitrary sufficiently
small annulus. Its parameters can depend on the original function,
but are fixed before a perturbation direction is specified. -/
def TraceConstruction : Prop :=
  ∀ {f : ℂ → ℂ} {c : ℂ} {R : ℝ},
    DifferentiableOn ℂ f disk → deriv f c = 0 → 0 < R → ‖c‖ + R < 1 →
    (∀ w ∈ closedBall c R, w ≠ c → deriv f w ≠ 0) →
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧ r < R ∧
      ∃ (E : Type) (_iG : NormedAddCommGroup E) (_iN : NormedSpace ℝ E)
        (_iC : CompleteSpace E) (T : TraceSpace E c ρ r), T.Substitutions f

theorem TraceConstruction.seam (h : TraceConstruction) : SeamConstruction := by
  intro f a b s c ht _ hr hc hd ha hb hs d
  have hcd : c ∈ disk := mem_disk.mpr (by linarith)
  have hm : c ∉ marked f := fun hx =>
    (ht.marked.mp hx).elim ha (fun he => he.elim hb hs)
  obtain ⟨R,hp,hR,hav,hreg⟩ := forcing_radius ht hcd hm
  obtain ⟨ρ,r,hρ,hrr,hrR,E,iG,iN,iC,T,hT⟩ := h (Data.holo ht) hd hp hR hreg
  exact ⟨E,iG,iN,iC,T.model hT hρ hrr hrR hR (Data.holo ht) hd hav hreg d⟩

end Goldberg.Surgery
