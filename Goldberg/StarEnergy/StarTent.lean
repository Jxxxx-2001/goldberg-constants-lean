import Goldberg.StarEnergy.StarCell

/-! Exact tent energy on a closed subgap. The four quadrants of the
product hat are bilinear. Shared faces cancel with opposite signs. -/
noncomputable section
namespace Goldberg.Star
open Set
set_option maxHeartbeats 390000
variable {W : ℂ → ℂ} {a t D : ℝ}

def ridgeL (a x : ℝ) := (3:ℝ)/8*(a+x)
def ridgeR (a x : ℝ) := x + ((3:ℝ)/8 - 3/(8*a)*x)*a

private theorem quad0 (ha : 0 < a) (hw : Good D W (-a) 0 (t-a) t) :
    face D W (t-a) t 0 (fun y => 3/8*(a+(y-t))) - face D W (t-a) t (-a) (fun _ => 0) +
    side D W (-a) 0 t (ridgeL a) -
    side D W (-a) 0 (t-a) (fun _ => 0) ≤ 3/32*a^2 := by
  have e := cell_bound (a:=(-a)) (b:=0) (l:=(t-a)) (r:=t) (by linarith) (by linarith) hw 0 (3/8) (3/(8*a)) (a-t)
  rw [show cell 0 (3/8) (3/(8*a)) (a-t) 0 = (fun y => 3/8*(a+(y-t))) by
        funext y; unfold cell; field_simp; ring,
      show cell 0 (3/8) (3/(8*a)) (a-t) (-a) = (fun _ => 0) by
        funext y; unfold cell; field_simp; ring,
      show (fun x => cell 0 (3/8) (3/(8*a)) (a-t) x t) = (ridgeL a) by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring,
      show (fun x => cell 0 (3/8) (3/(8*a)) (a-t) x (t-a)) = (fun _ => 0) by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring] at e
  exact e.trans (le_of_eq (by field_simp; ring))

private theorem quad1 (ha : 0 < a) (hw : Good D W (-a) 0 t (t+a)) :
    face D W t (t+a) 0 (fun y => 3/8*(a-(y-t))) - face D W t (t+a) (-a) (fun _ => 0) +
    side D W (-a) 0 (t+a) (fun _ => 0) -
    side D W (-a) 0 t (ridgeL a) ≤ 3/32*a^2 := by
  have e := cell_bound (a:=(-a)) (b:=0) (l:=t) (r:=(t+a)) (by linarith) (by linarith) hw 0 (-3/8) (-3/(8*a)) (-a-t)
  rw [show cell 0 (-3/8) (-3/(8*a)) (-a-t) 0 = (fun y => 3/8*(a-(y-t))) by
        funext y; unfold cell; field_simp; ring,
      show cell 0 (-3/8) (-3/(8*a)) (-a-t) (-a) = (fun _ => 0) by
        funext y; unfold cell; field_simp; ring,
      show (fun x => cell 0 (-3/8) (-3/(8*a)) (-a-t) x (t+a)) = (fun _ => 0) by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring,
      show (fun x => cell 0 (-3/8) (-3/(8*a)) (-a-t) x t) = (ridgeL a) by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring] at e
  exact e.trans (le_of_eq (by field_simp; ring))

private theorem quad2 (ha : 0 < a) (hw : Good D W 0 a (t-a) t) :
    face D W (t-a) t a (fun _ => a) - face D W (t-a) t 0 (fun y => 3/8*(a+(y-t))) +
    side D W 0 a t (ridgeR a) -
    side D W 0 a (t-a) id ≤ 23/32*a^2 := by
  have e := cell_bound (a:=0) (b:=a) (l:=(t-a)) (r:=t) (by linarith) (by linarith) hw 1 (3/8) (-3/(8*a)) (a-t)
  rw [show cell 1 (3/8) (-3/(8*a)) (a-t) a = (fun _ => a) by
        funext y; unfold cell; field_simp; ring,
      show cell 1 (3/8) (-3/(8*a)) (a-t) 0 = (fun y => 3/8*(a+(y-t))) by
        funext y; unfold cell; field_simp; ring,
      show (fun x => cell 1 (3/8) (-3/(8*a)) (a-t) x t) = (ridgeR a) by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring,
      show (fun x => cell 1 (3/8) (-3/(8*a)) (a-t) x (t-a)) = id by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring] at e
  exact e.trans (le_of_eq (by field_simp; ring))

private theorem quad3 (ha : 0 < a) (hw : Good D W 0 a t (t+a)) :
    face D W t (t+a) a (fun _ => a) - face D W t (t+a) 0 (fun y => 3/8*(a-(y-t))) +
    side D W 0 a (t+a) id -
    side D W 0 a t (ridgeR a) ≤ 23/32*a^2 := by
  have e := cell_bound (a:=0) (b:=a) (l:=t) (r:=(t+a)) (by linarith) (by linarith) hw 1 (-3/8) (3/(8*a)) (-a-t)
  rw [show cell 1 (-3/8) (3/(8*a)) (-a-t) a = (fun _ => a) by
        funext y; unfold cell; field_simp; ring,
      show cell 1 (-3/8) (3/(8*a)) (-a-t) 0 = (fun y => 3/8*(a-(y-t))) by
        funext y; unfold cell; field_simp; ring,
      show (fun x => cell 1 (-3/8) (3/(8*a)) (-a-t) x (t+a)) = id by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring,
      show (fun x => cell 1 (-3/8) (3/(8*a)) (-a-t) x t) = (ridgeR a) by
        funext x; dsimp only [cell, ridgeL, ridgeR, id_eq]; field_simp; ring] at e
  exact e.trans (le_of_eq (by field_simp; ring))

theorem tent (ha : 0 < a) (hw : Good D W (-a) a (t-a) (t+a)) :
    face D W (t-a) (t+a) a (fun _ => a) +
      side D W 0 a (t+a) id - side D W 0 a (t-a) id ≤
    a*((t+a)-(t-a))-3/8*a^2 := by
  have h₁ : -a ≤ 0 := by linarith
  have h₂ : t-a ≤ t := by linarith
  have h₃ : t ≤ t+a := by linarith
  have h0 := quad0 ha (hw.sub le_rfl ha.le le_rfl h₃)
  have h1 := quad1 ha (hw.sub le_rfl ha.le h₂ le_rfl)
  have h2 := quad2 ha (hw.sub h₁ le_rfl le_rfl h₃)
  have h3 := quad3 ha (hw.sub h₁ le_rfl h₂ le_rfl)
  have hfa := hw (-a) (left_mem_Icc.mpr (h₁.trans ha.le))
  have hfb := hw a (right_mem_Icc.mpr (h₁.trans ha.le))
  rw [face_zero h₂ (fun y hy => hfa y ⟨hy.1,hy.2.trans h₃⟩),
    side_zero h₁ (fun x hx => hw x ⟨hx.1,hx.2.trans ha.le⟩ (t-a) (left_mem_Icc.mpr (h₂.trans h₃)))] at h0
  rw [face_zero h₃ (fun y hy => hfa y ⟨h₂.trans hy.1,hy.2⟩),
    side_zero h₁ (fun x hx => hw x ⟨hx.1,hx.2.trans ha.le⟩ (t+a) (right_mem_Icc.mpr (h₂.trans h₃)))] at h1
  rw [← face_add h₂ h₃ hfb]
  linarith only [h0,h1,h2,h3]

end Goldberg.Star
