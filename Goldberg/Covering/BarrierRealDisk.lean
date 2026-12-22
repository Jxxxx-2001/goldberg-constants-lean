import Goldberg.Covering.BarrierRealSymmetric

/-! The two symmetric Jordan domains and their distinguished boundary points. -/
noncomputable section
namespace Goldberg.Barrier
open Complex Set TauCeti
open scoped ComplexConjugate

theorem lensBottom_zero : lensBottom 0 = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  norm_num
  have hd : 0 < 2 + Real.sqrt 2 := by positivity
  rw [le_div_iff₀ hd]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem lensTop_zero : lensTop 0 = 1 := by norm_num [lensTop]

theorem lens_zero_frontier : (0:ℂ) ∈ frontier lens := by
  rw [lens,lens_pair.frontier_iff]
  exact ⟨by norm_num,.inl lensBottom_zero.symm⟩

theorem lens_mid : point 0 (1/2) ∈ lens := by
  simp [lens,region,lensBottom_zero,lensTop_zero]
  norm_num

theorem lens_symmetry : MapsTo (fun z : ℂ => -conj z) lens lens := by
  intro z hz
  simp only [lens,region,mem_ofPred_eq,neg_re,neg_im,conj_re,conj_im,neg_neg,
    lensBottom,lensTop,neg_sq,abs_neg] at *
  exact ⟨⟨by linarith [hz.1.2],by linarith [hz.1.1]⟩,hz.2⟩

theorem upperDisk_pair : GraphPair (fun _ => 0) lensTop := by
  refine ⟨continuous_const,lens_pair.hi,?_,?_,?_⟩
  · intro x hx
    exact Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])
  · norm_num [lensTop]
  · norm_num [lensTop]

theorem upperDisk_graph : upperDisk = region (fun _ => 0) lensTop := by
  ext z
  simp only [upperDisk,region,mem_ofPred_eq,lensTop,normSq_apply]
  constructor
  · rintro ⟨hi,hs⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,hi,Real.lt_sqrt_of_sq_lt (by nlinarith)⟩
  rintro ⟨_,hi,hs⟩
  rw [Real.lt_sqrt hi.le] at hs
  exact ⟨hi,by nlinarith⟩

theorem upperDisk_jordan : IsJordanDomain upperDisk := by
  rw [upperDisk_graph]
  exact upperDisk_pair.jordan

theorem upperDisk_I_frontier : I ∈ frontier upperDisk := by
  rw [upperDisk_graph,upperDisk_pair.frontier_iff]
  exact ⟨by norm_num,.inr lensTop_zero.symm⟩

theorem upperDisk_one_frontier : (1:ℂ) ∈ frontier upperDisk := by
  rw [upperDisk_graph,upperDisk_pair.frontier_iff]
  exact ⟨by norm_num,.inl rfl⟩

theorem upperDisk_mid : point 0 (1/2) ∈ upperDisk := by
  norm_num [upperDisk,normSq_apply]

theorem upperDisk_symmetry : MapsTo (fun z : ℂ => -conj z) upperDisk upperDisk := by
  intro z hz
  simpa [upperDisk] using hz

end Goldberg.Barrier
