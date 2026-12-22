import Goldberg.DerivativeBounds.CoreRealOK

/-! Complete coverage of ξ ∈ [0,B] by the six rational rows. -/
noncomputable section
namespace Goldberg.Cert

variable {B ξ : ℝ}

theorem certificate_21 (hL : 1.929 ≤ B) (hH : B ≤ 1.930)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ B) :
    RowEstimate 0.0255 0.026 0.7 0.17 59 2 15 19 15 19 34 5 6 B ξ := by
  have hL' : (lo true:ℝ) ≤ B := by norm_num [lo]; linarith
  have hH' : B ≤ (hi true:ℝ) := by norm_num [hi]; linarith
  by_cases h1 : ξ ≤ 8*B/100
  · have h := row_estimate (ξ := ξ) row1.1 row1.2 hL' hH'
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num [time,size,terms,degree] at h
    norm_num
    exact h
  by_cases h2 : ξ ≤ 32*B/100
  · have h := row_estimate (ξ := ξ) row2.1 row2.2 hL' hH'
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num [time,size,terms,degree] at h
    norm_num
    exact h
  by_cases h3 : ξ ≤ 75*B/100
  · have h := row_estimate (ξ := ξ) row3.1 row3.2 hL' hH'
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num [time,size,terms,degree] at h
    norm_num
    exact h
  have h := row_estimate (ξ := ξ) row4.1 row4.2 hL' hH'
    (by norm_num; linarith) (by norm_num; linarith)
  norm_num [time,size,terms,degree] at h
  norm_num
  exact h

private theorem estimate_three {m a b c d goal : ℚ} (hL : 0.636 ≤ B) (hH : B ≤ 0.637)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ B)
    (h₅ : ok false 5543 12749 14538 1400 1260 m a b c d goal)
    (h₆ : ok false 12749 7531 14554 1072 1822 m a b c d goal) :
    RowEstimate 0.0255 0.026 0.7 0.14 66 m a b c d goal 3 4 B ξ := by
  have hL' : (lo false:ℝ) ≤ B := by norm_num [lo]; linarith
  have hH' : B ≤ (hi false:ℝ) := by norm_num [hi]; linarith
  by_cases h : ξ ≤ 42*B/100
  · have he := row_estimate (ξ := ξ) row5.1 h₅ hL' hH'
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num [time,size,terms,degree] at he
    norm_num
    exact he
  · have he := row_estimate (ξ := ξ) row6.1 h₆ hL' hH'
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num [time,size,terms,degree] at he
    norm_num
    exact he

theorem certificate_31_zero (hL : 0.636 ≤ B) (hH : B ≤ 0.637)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ B) :
    RowEstimate 0.0255 0.026 0.7 0.14 66 3 7 29 21 34 19 3 4 B ξ := by
  simpa only [Rat.cast_ofNat,Rat.cast_one] using
    estimate_three hL hH hξ hξ' row5.2.1 row6.2.1

theorem certificate_31_one (hL : 0.636 ≤ B) (hH : B ≤ 0.637)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ B) :
    RowEstimate 0.0255 0.026 0.7 0.14 66 1 10 28 6 20 19 3 4 B ξ := by
  simpa only [Rat.cast_ofNat,Rat.cast_one] using
    estimate_three hL hH hξ hξ' row5.2.2.1 row6.2.2.1

theorem certificate_32_zero (hL : 0.636 ≤ B) (hH : B ≤ 0.637)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ B) :
    RowEstimate 0.0255 0.026 0.7 0.14 66 3 21 34 7 29 33 3 4 B ξ := by
  simpa only [Rat.cast_ofNat,Rat.cast_one] using
    estimate_three hL hH hξ hξ' row5.2.2.2.1 row6.2.2.2.1

theorem certificate_32_one (hL : 0.636 ≤ B) (hH : B ≤ 0.637)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ B) :
    RowEstimate 0.0255 0.026 0.7 0.14 66 2 26 26 4 13 36 3 4 B ξ := by
  simpa only [Rat.cast_ofNat,Rat.cast_one] using
    estimate_three hL hH hξ hξ' row5.2.2.2.2 row6.2.2.2.2

end Goldberg.Cert
