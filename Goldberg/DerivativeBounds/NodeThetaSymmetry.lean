import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-! Periodicity and reflection of the two integral theta constants. -/
noncomputable section
namespace Goldberg.Node
open Complex
open scoped Real ComplexConjugate

theorem theta_period (p : ℕ) (τ : ℂ) :
    jacobiTheta (2 * (p:ℂ) + τ) = jacobiTheta τ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2*((p.succ:ℕ):ℂ) + τ = 2 + (2*(p:ℂ)+τ) by push_cast; ring,
      jacobiTheta_two_add,ih]

theorem theta_conj (τ : ℂ) : jacobiTheta (-conj τ) = conj (jacobiTheta τ) := by
  unfold jacobiTheta
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [← Complex.exp_conj]
  simp only [map_mul, map_pow, map_intCast,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

theorem theta_symmetry (p : ℕ) (τ : ℂ) :
    jacobiTheta (2*(p:ℂ)-conj τ) = conj (jacobiTheta τ) := by
  rw [sub_eq_add_neg,theta_period,theta_conj]

theorem theta_symmetry_four (p : ℕ) (τ : ℂ) :
    jacobiTheta (2*(p:ℂ)-conj τ+1) = conj (jacobiTheta (τ+1)) := by
  rw [← theta_symmetry (p+1) (τ+1),map_add,map_one]
  congr 1
  push_cast
  ring

end Goldberg.Node
