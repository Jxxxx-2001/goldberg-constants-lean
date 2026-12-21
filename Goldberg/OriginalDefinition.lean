import Goldberg.Basic

/-! Independent check of the competitor class and radius in the formulation
on p. 1 of Bergweiler–Eremenko. The comparison class counts fibres via the
first nonzero derivative on a finite set of distinct points. -/
noncomputable section
namespace Goldberg.DefinitionReview
open Set
open scoped Classical ENat Topology

/-- Exactly the distinct preimages of w in the open disk. Their multiplicities
are the positive indices of the first nonzero derivative of f - w. -/
def Total (f : ℂ → ℂ) (w : ℂ) (m : ℕ) : Prop :=
  ∃ (S : Finset ℂ) (k : ℂ → ℕ),
    (∀ z, z ∈ S ↔ ‖z‖ < 1 ∧ f z = w) ∧
    (∀ z ∈ S, 0 < k z ∧
      (∀ j < k z, iteratedDeriv j (fun u => f u - w) z = 0) ∧
      iteratedDeriv (k z) (fun u => f u - w) z ≠ 0) ∧
    (∑ z ∈ S, k z) = m

/-- The pole count in this holomorphic class is zero. -/
def F₂ (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z) ∧
  ∃ m n : ℕ, Total f 0 m ∧ Total f 1 n ∧ m ≠ n ∧ m ≠ 0 ∧ n ≠ 0

/-- A maximum of the moduli, with an explicit witness of attainment. -/
def MaxRadius (f : ℂ → ℂ) (r : ℝ) : Prop :=
  (∃ z : ℂ, ‖z‖ < 1 ∧ (f z = 0 ∨ f z = 1) ∧ ‖z‖ = r) ∧
  ∀ z : ℂ, ‖z‖ < 1 → (f z = 0 ∨ f z = 1) → ‖z‖ ≤ r

def paperRadii : Set ℝ := {r | ∃ f : ℂ → ℂ, F₂ f ∧ MaxRadius f r}

variable {f g : ℂ → ℂ} {w : ℂ} {m : ℕ} {A : Multiset ℂ}

theorem total_iff (hf : DifferentiableOn ℂ f disk) :
    Total f w m ↔ ∃ A : Multiset ℂ, Zeros (fun u => f u - w) A ∧ A.card = m := by
  let h := fun u => f u - w
  have hd : DifferentiableOn ℂ h disk := hf.sub (differentiableOn_const w)
  have ha (z) (hz : z ∈ disk) : AnalyticAt ℂ h z :=
    hd.analyticAt (disk_open.mem_nhds hz)
  constructor
  · rintro ⟨S,k,hs,hk,rfl⟩
    let A := ∑ z ∈ S, Multiset.replicate (k z) z
    have hc (z) : A.count z = if z ∈ S then k z else 0 := by
      simp [A,Multiset.count_sum',Multiset.count_replicate]
    have hs' (z) (hz : z ∈ A) : z ∈ S := by
      by_contra hne
      exact (Multiset.count_eq_zero.mp (by simp [hc,hne])) hz
    refine ⟨A,⟨fun z hz => mem_disk.mpr ((hs z).mp (hs' z hz)).1,?_⟩,?_⟩
    · intro z hz
      rw [hc]
      by_cases hS : z ∈ S
      · simp only [hS,↓reduceIte]
        exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha _ hz)).mpr (hk z hS).2
      · simp only [hS,↓reduceIte,Nat.cast_zero]
        apply (ha _ hz).analyticOrderAt_eq_zero.mpr
        exact sub_ne_zero.mpr (fun e => hS ((hs z).mpr ⟨mem_disk.mp hz,e⟩))
    · rw [← Multiset.sum_count_eq_card hs']
      exact Finset.sum_congr rfl fun z hz => by simp [hc,hz]
  · rintro ⟨A,hA,rfl⟩
    refine ⟨A.toFinset,fun z => A.count z,?_,?_,Multiset.toFinset_sum_count_eq A⟩
    · intro z
      rw [Multiset.mem_toFinset,hA.mem_iff hd]
      simp [sub_eq_zero]
    · intro z hz
      have hmem := Multiset.mem_toFinset.mp hz
      have hin := hA.inside z hmem
      exact ⟨Multiset.count_pos.mpr hmem,
        (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha _ hin)).mp (hA.order z hin)⟩

theorem zeros_neg : Zeros (-f) A ↔ Zeros f A := by
  constructor
  · intro h
    exact ⟨h.inside,fun z hz => by simpa only [analyticOrderAt_neg] using h.order z hz⟩
  · intro h
    exact ⟨h.inside,fun z hz => by rw [analyticOrderAt_neg,h.order z hz]⟩

theorem zeros_iff (hf : DifferentiableOn ℂ f disk) :
    Total f 0 m ↔ ∃ A : Multiset ℂ, Zeros f A ∧ A.card = m := by
  simpa only [sub_zero] using (total_iff (w := 0) (m := m) hf)

theorem ones_iff (hf : DifferentiableOn ℂ f disk) :
    Total f 1 m ↔ ∃ A : Multiset ℂ, Zeros (swap f) A ∧ A.card = m := by
  have he : (fun u => f u - 1) = -swap f := by ext u; simp [swap]
  simp only [total_iff hf,he,zeros_neg]

theorem admissible_iff : Admissible f ↔ F₂ f := by
  constructor
  · rintro ⟨A,B,hd,hA,hB,hne⟩
    exact ⟨fun _ hz => hd.holo.analyticAt (disk_open.mem_nhds (mem_disk.mpr hz)),
      A.card,B.card,(zeros_iff hd.holo).mpr ⟨A,hd.zeros,rfl⟩,
      (ones_iff hd.holo).mpr ⟨B,hd.ones,rfl⟩,hne,hA.ne',hB.ne'⟩
  · rintro ⟨ha,m,n,hm,hn,hne,h₀,h₁⟩
    have hd : DifferentiableOn ℂ f disk := fun z hz =>
      (ha z (mem_disk.mp hz)).differentiableAt.differentiableWithinAt
    obtain ⟨A,hA,rfl⟩ := (zeros_iff hd).mp hm
    obtain ⟨B,hB,rfl⟩ := (ones_iff hd).mp hn
    exact ⟨A,B,⟨hd,hA,hB⟩,Nat.pos_of_ne_zero h₀,Nat.pos_of_ne_zero h₁,hne⟩

theorem max_radius (hf : Admissible f) : MaxRadius f (radius f) := by
  obtain ⟨A,B,hd,hA,_,_⟩ := hf
  let S := A.toFinset ∪ B.toFinset
  have hm (z) : z ∈ S ↔ z ∈ marked f := by simp [S,hd.marked_iff]
  obtain ⟨u,hu⟩ := Multiset.card_pos_iff_exists_mem.mp hA
  have hs : S.Nonempty := ⟨u,(hm _).mpr (hd.marked_iff.mpr (Or.inl hu))⟩
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image (fun w : ℂ => ‖w‖) hs
  have h := (hm _).mp hz
  have ha : IsGreatest ((fun w : ℂ => ‖w‖) '' marked f) ‖z‖ := by
    refine ⟨mem_image_of_mem _ h,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hmax w ((hm _).mpr hw)
  exact ⟨⟨z,mem_disk.mp h.1,h.2,ha.csSup_eq.symm⟩,fun _ hi hv => le_radius ⟨mem_disk.mpr hi,hv⟩⟩

theorem MaxRadius.eq {r : ℝ} (h : MaxRadius f r) : radius f = r := by
  obtain ⟨⟨z,hz,he,hn⟩,hh⟩ := h
  have ha : IsGreatest ((fun w : ℂ => ‖w‖) '' marked f) r := by
    refine ⟨⟨z,⟨mem_disk.mpr hz,he⟩,hn⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hh w (mem_disk.mp hw.1) hw.2
  exact ha.csSup_eq

theorem radii_eq : radii = paperRadii := by
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,admissible_iff.mp hf,max_radius hf⟩
  · rintro ⟨f,hf,hr⟩
    exact ⟨f,admissible_iff.mpr hf,hr.eq⟩

theorem inf_eq : A₂ = sInf paperRadii := congrArg sInf radii_eq

end Goldberg.DefinitionReview
