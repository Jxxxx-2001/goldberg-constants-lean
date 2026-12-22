import Goldberg.Monodromy.OuterLiftPeripheral

/-! A small positive loop around a single marked point has an explicit
logarithm for its image coordinate. Multiplicity appears as the endpoint increment. -/
noncomputable section
namespace Goldberg.Outer
open Set TwoPoint Metric
open BelgianChocolate.ModularLambdaRatio BelgianChocolate.FirstAnnulus
open scoped Topology
set_option maxHeartbeats 700000

variable {f : ℂ → ℂ} {a s : ℂ}

def pit (a s : ℂ) (b : Bool) : ℂ := if b then a else s
def mult (b : Bool) : ℕ := if b then 2 else 1
def side (f : ℂ → ℂ) (b : Bool) (z : ℂ) : ℂ := if b then f z else 1 - f z

def Single {x : markedDisk a s} (γ : Path x x) (b : Bool) : Prop :=
  ∃ l : unitInterval → ℂ, Continuous l ∧
    (∀ t, Complex.exp (l t) = (γ t : ℂ) - pit a s b) ∧ l 1 - l 0 = period

theorem triple_factor (hf : Triple f a a s) (b : Bool) :
    ∃ G : ℂ → ℂ, ContinuousOn G disk ∧
      ∀ z ∈ disk, side f b z = (z - pit a s b) ^ mult b * Complex.exp (G z) := by
  cases b
  · obtain ⟨g,hg,he⟩ := Critical.factor_zeros (swap_holo (Data.holo hf)) (Data.ones hf)
    refine ⟨g,hg.continuousOn,fun z hz => ?_⟩
    simpa [side,swap,pit,mult,Critical.zeroProduct] using he z hz
  · obtain ⟨g,hg,he⟩ := Critical.factor_triple hf
    refine ⟨g,hg.continuousOn,fun z hz => ?_⟩
    simpa [side,pit,mult,pow_two] using he z (mem_disk.mp hz)

theorem single_turn (hf : Triple f a a s) (b : Bool) :
    ∃ r : ℝ, 0 < r ∧ ∀ {x : markedDisk a s} (γ : Path x x),
      (∀ t, ‖(γ t : ℂ) - pit a s b‖ < r) → Single γ b →
      ∃ φ : unitInterval → ℂ, Continuous φ ∧ (∀ t, (φ t).re < 0) ∧
        (∀ t, Complex.exp (φ t) = side f b (γ t)) ∧
        φ 1 - φ 0 = mult b * period := by
  have h₀ : pit a s b ∈ disk ∧ side f b (pit a s b) = 0 := by
    cases b
    · exact ⟨hf.at_s.1,sub_eq_zero.mpr hf.at_s.2.symm⟩
    · exact hf.at_a
  have hc : ContinuousOn (side f b) disk := by
    cases b
    · exact (swap_holo (Data.holo hf)).continuousOn
    · exact (Data.holo hf).continuousOn
  have hn : ∀ᶠ z in 𝓝 (pit a s b), ‖side f b z‖ < 1 :=
    ((hc.continuousAt (disk_open.mem_nhds h₀.1)).norm).eventually
      (gt_mem_nhds (by simp [h₀.2]))
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff_ball.mp hn
  obtain ⟨G,hG,he⟩ := triple_factor hf b
  refine ⟨r,hr,?_⟩
  intro x γ hsmall hγ
  obtain ⟨l,hl,hel,hp⟩ := hγ
  let φ (t : unitInterval) := (mult b:ℂ) * l t + G (γ t)
  have hφ (t : unitInterval) : Complex.exp (φ t) = side f b (γ t) := by
    unfold φ
    rw [Complex.exp_add,Complex.exp_nat_mul,hel,he _ (γ t).property.1]
  refine ⟨φ,(continuous_const.mul hl).add (hG.comp_continuous
    (continuous_subtype_val.comp γ.continuous) (fun t => (γ t).property.1)),?_,hφ,?_⟩
  · intro t
    rw [←Real.exp_lt_one_iff,← Complex.norm_exp,hφ]
    exact hR _ (mem_ball_iff_norm.mpr (hsmall t))
  · unfold φ
    rw [γ.source,γ.target,add_sub_add_right_eq_sub,←mul_sub,hp]

def SourceCusp {x : markedDisk a s} (b : Bool)
    (u : FundamentalGroup (markedDisk a s) x) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ (y : markedDisk a s) (tail : Path x y) (γ : Path y y),
    (∀ t, ‖(γ t : ℂ) - pit a s b‖ < r) ∧ Single γ b ∧
    u = .of (.mk ((tail.trans γ).trans tail.symm))

def TargetPower : Prop :=
  ∀ {b c : Omega} (tail : Path b c) (γ : Path c c) (isZero : Bool) (n : ℕ)
    (φ : unitInterval → ℂ), Continuous φ → (∀ t, (φ t).re < 0) →
    (∀ t, Complex.exp (φ t) = if isZero then (γ t : ℂ) else 1 - (γ t : ℂ)) →
    φ 1 - φ 0 = n * period →
    ∃ α : Path b b, HasPeripheralLabel α (if isZero then zeroCuspDeck else oneCuspDeck) ∧
      classOf ((tail.trans γ).trans tail.symm) = classOf α ^ n

theorem SourceCusp.image {x : markedDisk a s} {b : Bool}
    {u : FundamentalGroup (markedDisk a s) x} (h : SourceCusp b u) (ht : TargetPower)
    (hf : Triple f a a s) :
    ∃ α : Path (hf.puncturedMap x) (hf.puncturedMap x),
      HasPeripheralLabel α (if b then zeroCuspDeck else oneCuspDeck) ∧
      FundamentalGroup.map hf.puncturedMap x u = classOf α ^ mult b := by
  obtain ⟨r,hr,hR⟩ := single_turn hf b
  obtain ⟨y,tail,γ,hsmall,hγ,rfl⟩ := h r hr
  obtain ⟨φ,hc,hn,he,hp⟩ := hR γ hsmall hγ
  obtain ⟨α,hα,ha⟩ := ht (tail.map hf.puncturedMap.continuous)
    (γ.map hf.puncturedMap.continuous) b (mult b) φ hc hn he hp
  refine ⟨α,hα,?_⟩
  rw [← ha]
  change classOf (((tail.trans γ).trans tail.symm).map hf.puncturedMap.continuous) = _
  erw [Path.map_trans,Path.map_trans,Path.map_symm]

end Goldberg.Outer
