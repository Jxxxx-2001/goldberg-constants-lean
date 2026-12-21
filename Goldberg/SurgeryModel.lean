import Goldberg.SurgeryGlue
import Goldberg.SurgerySeam
import Goldberg.SurgeryVariation

/-! Banach-space hypotheses for solving the seam equation by the
implicit function theorem. See Goldberg.SurgeryRealization for the construction. -/

open Filter Metric Set
open scoped Topology
noncomputable section
namespace Goldberg.Surgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartValue (β : ℂ) (q : E) (L : ℂ → E →L[ℝ] ℂ) (x : ℝ × E) (w : ℂ) : ℂ :=
  exterior β q L (fun _ => x.2) (x.1,w)

def shrink (β : ℂ) (q : E) := 1 + M₀ β q ^ 2

/-- E should represent traces on an annulus, I and O the two extension
operators, F and G substitution normalized by the fixed inverse derivative.
The functional eval undoes that normalization at a point of the overlap. -/
structure SeamModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → ℂ) (c : ℂ) (d : ℂ × ℂ) where
  ρ : ℝ
  r : ℝ
  R : ℝ
  hp : 0 < ρ
  hρ : ρ < r
  hr : r < R
  hR : ‖c‖ + R < 1
  avoids : ∀ w ∈ closedBall c R, f w ∉ ({0,1} : Set ℂ)
  g : ℂ → ℂ
  cont : ContinuousOn g (closedBall c R)
  z : E
  B : E
  I : E →L[ℝ] E
  O : E →L[ℝ] E
  jump : I - O = .id ℝ E
  F : E → E
  G : E → E
  holoF : AnalyticAt ℝ F z
  holoG : AnalyticAt ℝ G z
  normF : HasFDerivAt F (.id ℝ E) z
  inside : ℂ → E →L[ℝ] ℂ
  outside : ℂ → E →L[ℝ] ℂ
  coeff : E → ℕ → ℂ
  summable : ∀ x, Summable (fun n => ‖coeff x n‖)
  coeff_le : ∀ x, (∑' n, ‖coeff x n‖) ≤ ‖x‖
  one_mode : coeff (G z) = poleMode d.2 ρ
  out_formula : ∀ w : ℂ, ‖w‖ ≤ 1 → ρ ≤ ‖w-c‖ → ∀ x,
    outside w x = outerSeries c ρ (coeff x) w
  in_bound : ∀ w ∈ closedBall c ρ, ∀ x : E, ‖inside w x‖ ≤ 2 * ‖x‖
  analytic : ∀ v : ℝ → E, v 0 = 0 → AnalyticAt ℝ v 0 →
    ∀ p ∈ marked f, AnalyticAt ℝ (exterior d.1 (G z) outside v) (0,p)
  eval : ℂ → E →L[ℝ] ℂ
  readout : ∀ᶠ x in 𝓝 ((0:ℝ),(0:E)),
    let K := shrink d.1 (G z)
    let u := chartValue d.1 (G z) inside x
    let v := chartValue d.1 (G z) outside x
    DiffContOnCl ℂ v (collar c ρ) ∧
    DifferentiableOn ℂ (fun w => f (u w) + x.1 • g (u w)) (ball c r) ∧
    ∀ w ∈ collar c ρ ∩ ball c r,
      eval w (F (traceMap K z B I x)) = f (u w) ∧
      eval w (G (traceMap K z B I x)) = g (u w) ∧
      eval w (F (traceMap K z B O x)) = f (v w)

variable [CompleteSpace E] {f : ℂ → ℂ} {c : ℂ} {d : ℂ × ℂ}

theorem SeamModel.realize (m : SeamModel E f c d) (hf : DifferentiableOn ℂ f disk) :
    ∃ D : Set ℂ, ∃ φ : ℝ × ℂ → ℂ, Deformation f c d D φ := by
  let K := shrink d.1 (m.G m.z)
  obtain ⟨v,hv,ha,hd,_,he⟩ := seam_solution K m.B m.jump m.holoF m.holoG m.normF
  have hv' : Tendsto v (𝓝 0) (𝓝 0) := by simpa [hv] using ha.continuousAt.tendsto
  have hx : Tendsto (fun t => (t,v t)) (𝓝 0) (𝓝 ((0:ℝ),(0:E))) :=
    tendsto_id.prodMk_nhds hv'
  have hr := hx.eventually m.readout
  refine ⟨_,_,deformation_of_overlap m.hp m.hρ m.hr m.hR hf m.cont m.avoids d
    m.coeff m.summable m.coeff_le m.out_formula m.in_bound hv hd m.one_mode
    (m.analytic v hv ha) ?_ ?_⟩
  · filter_upwards [hr] with t ht
    exact ht.1
  · filter_upwards [hr.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    refine ⟨ht.2.1, ?_⟩
    intro w hw
    obtain ⟨hi,hg,ho⟩ := ht.2.2 w hw
    have e := congrArg (m.eval w) ht'.2
    rw [map_add,map_smul,hi,hg,ho] at e
    exact e.symm

theorem hasDeformations_of_models (hf : DifferentiableOn ℂ f disk)
    (h : ∀ d, Nonempty (SeamModel E f c d)) : HasDeformations f c := by
  intro d
  obtain ⟨m⟩ := h d
  exact m.realize hf

end Goldberg.Surgery
