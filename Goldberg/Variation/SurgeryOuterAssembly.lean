import Goldberg.Variation.SurgeryOuterModes

/-! Assembly from coefficient bounds, finitely supported modes, uniqueness
of evaluation on the overlap, and the single reflected operator. -/
noncomputable section
namespace Goldberg.Surgery
open Complex Set
open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℕ → E →L[ℝ] ℂ} {c : ℂ} {ρ r : ℝ}

def laurentRead (c : ℂ) (ρ r : ℝ) (A B : ℕ → E →L[ℝ] ℂ) (w : ℂ) (v : E) : ℂ :=
  laurentValue c ρ r (fun n => A n v) (fun n => B n v) w

theorem traceSpace_of_laurent (hp : 0 < ρ) (hρ : ρ < r) (hr : ‖c‖ + r < 1)
    (ha : ∀ x, Summable (fun n => ‖A n x‖))
    (hb : ∀ x, Summable (fun n => ‖B n x‖))
    (hn : ∀ x, (∑' n, ‖A n x‖) + (∑' n, ‖B n x‖) ≤ ‖x‖)
    (hpoly : ∀ a b d : ℂ, ∃ v, (fun n => A n v) = 0 ∧
      (fun n => B n v) = quadraticMode a b d)
    (hpole : ∀ a : ℂ, ∃ v, (fun n => A n v) = poleMode a ρ ∧ (fun n => B n v) = 0)
    (hsep : ∀ u v, (∀ w ∈ overlap c ρ r,
      laurentRead c ρ r A B w u = laurentRead c ρ r A B w v) → u = v)
    (O : E →L[ℝ] E) (hO : ∀ w ∈ overlap c ρ r, ∀ v,
      laurentRead c ρ r A B w (O v) = outerSeries c ρ (fun n => A n v) w) :
    ∃ T : TraceSpace E c ρ r, T.coeff = A ∧
      (∀ w ∈ overlap c ρ r, ∀ v, T.e w v = laurentRead c ρ r A B w v) ∧
      (∀ w ∈ overlap c ρ r, ∀ v, ‖T.e w v‖ ≤ ‖v‖) := by
  have ha' : ∀ x, (∑' n, ‖A n x‖) ≤ ‖x‖ :=
    fun x => (le_add_of_nonneg_right (tsum_nonneg (fun n => norm_nonneg (B n x)))).trans (hn x)
  have hb' : ∀ x, (∑' n, ‖B n x‖) ≤ ‖x‖ :=
    fun x => (le_add_of_nonneg_left (tsum_nonneg (fun n => norm_nonneg (A n x)))).trans (hn x)
  obtain ⟨e,he⟩ := exists_laurent_eval hp hρ hr ha ha' hb hb'
  have he' (w : ℂ) (hw : w ∈ overlap c ρ r) (v : E) :
      e w v = laurentRead c ρ r A B w v := he w hw v
  obtain ⟨z,hz₀,hz₁⟩ := hpoly c r 0
  have fields (β : ℂ) : ∃ v, ∀ w ∈ overlap c ρ r, e w v = fieldB β w := by
    obtain ⟨v,hv₀,hv₁⟩ := hpoly (fieldB β c) (-2*conj β*c*r) (-conj β*r^2)
    refine ⟨v,fun w hw => ?_⟩
    rw [he w hw,hv₀,hv₁,laurent_field (hp.trans hρ)]
  choose F hF using fields
  let L : LaurentCoordinates E c ρ r := {
    neg := A
    pos := B
    neg_sum := ha
    pos_sum := hb
    neg_bound := ha'
    pos_bound := hb'
    e := e
    read := he
    sep := fun u v huv => hsep u v (by
      intro w hw
      rw [← he' w hw,← he' w hw,huv w hw])
    z := z
    coord := by
      intro w hw
      rw [he w hw,hz₀,hz₁,laurent_coord (hp.trans hρ)]
    B := F
    field := hF
    O := O
    readO := fun w hw v => (he' w hw (O v)).trans (hO w hw v)
    pole := by
      intro a
      obtain ⟨u,hu₀,hu₁⟩ := hpole a
      refine ⟨u,?_,hu₀⟩
      intro w hw
      rw [he w hw,hu₀,hu₁,laurent_pole hp] }
  exact ⟨L.toTraceSpace hp hρ hr,rfl,he',fun _ hw => L.contractive hp hρ hw hn⟩

end Goldberg.Surgery
