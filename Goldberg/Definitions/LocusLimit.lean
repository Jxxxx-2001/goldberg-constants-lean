import Goldberg.Monodromy.OuterCompact
import Goldberg.Minimization.Attainment
import Goldberg.Definitions.Hurwitz
import Goldberg.Definitions.NormalFamily

/-! Sequential compactness and preservation of complete marked fibres. -/
noncomputable section
namespace Goldberg
open Set Filter Metric
open scoped Topology

theorem triples_subsequence (F : ℕ → ℂ → ℂ) (x : ℕ → Marks) (p : Marks)
    (ht : ∀ n, Triple (F n) (x n).1 (x n).2.1 (x n).2.2)
    (hr : ∀ n, radius (F n) ≤ 0.0255) (hp : Tendsto x atTop (𝓝 p))
    (hb : ∀ z ∈ outerBand, ∃ V ∈ 𝓝 z, UniformBound F V) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) f atTop disk ∧
      Triple f p.1 p.2.1 p.2.2 ∧ radius f ≤ 0.0255 := by
  have hh : ∀ n, DifferentiableOn ℂ (F n) disk := fun n => Data.holo (ht n)
  obtain ⟨φ,f,hφ,hf,hlim⟩ := normal_family F hh (band_to_disk hh hb)
  have hrad : max (max ‖p.1‖ ‖p.2.1‖) ‖p.2.2‖ ≤ 0.0255 := by
    apply le_of_tendsto ((hp.fst_nhds.norm.max hp.snd_nhds.fst_nhds.norm).max hp.snd_nhds.snd_nhds.norm)
    exact Eventually.of_forall fun n => ((ht n).radius_eq ▸ hr n :
      max (max ‖(x n).1‖ ‖(x n).2.1‖) ‖(x n).2.2‖ ≤ 0.0255)
  have hd : ∀ z : ℂ, ‖z‖ ≤ 0.0255 → z ∈ disk :=
    fun z hz => mem_disk.mpr (hz.trans_lt (by norm_num))
  have hav := max_le_iff.mp hrad
  have hab := max_le_iff.mp hav.1
  have hs := hp.comp hφ.tendsto_atTop
  have h : Triple f p.1 p.2.1 p.2.2 :=
    triple_limit (fun i => ht (φ i)) hf hlim hs.fst_nhds hs.snd_nhds.fst_nhds hs.snd_nhds.snd_nhds
      (hd _ hab.1) (hd _ hab.2) (hd _ hav.2)
  exact ⟨φ,f,hφ,hlim,h,h.radius_eq.trans_le hrad⟩

theorem locus_closed_of_bounded
    (hbound : ∀ (F : ℕ → ℂ → ℂ), (∀ i, Admissible (F i)) →
      (∀ i, radius (F i) ≤ 0.0255) →
      ∀ z ∈ outerBand, ∃ V ∈ 𝓝 z, UniformBound F V) :
    IsClosed locus := by
  apply isSeqClosed_iff_isClosed.mp
  intro x p hx hp
  change ∀ i, ∃ f, Triple f (x i).1 (x i).2.1 (x i).2.2 ∧ radius f ≤ 0.0255 at hx
  choose F ht hr using hx
  obtain ⟨_,f,_,_,h,hsmall⟩ := triples_subsequence F x p ht hr hp
    (hbound F (fun i => (ht i).admissible) hr)
  exact ⟨f,h,hsmall⟩

end Goldberg
