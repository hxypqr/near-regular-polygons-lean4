import Polygon.OrbitArmBlocks

/-! # Short blocks with two rows -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n m : ℕ} {T Z l : ℝ}

theorem small_gates (hn : 5 ≤ n) (hm : 0 < m) (hl : 0 < l)
    (ho : offset n m T Z = co n 1)
    (hz : l*bigZ n ≤ Z) (he : Z+littleZ n ≤ chordX n l) :
    ClearRow n (steep n m l) (-1) 1 (m+1) 1 1
      T Z ∧
    ClearRow n (steep n m l) (-1) 3 (m-1) (-1) (-1)
      (T + (↑(m+1 : ℕ):ℝ)*(C n*w n 1)) (Z + w n 1) ∧
    offset n m ((T + (↑(m+1 : ℕ):ℝ)*(C n*w n 1)) + (↑(m-1 : ℕ):ℝ)*(C n*w n 3))
      (Z+littleZ n) = co n 1 := by
  let T1 := T + (↑(m+1 : ℕ):ℝ)*(C n*w n 1)
  let Z1 := Z + w n 1
  let T2 := T1 + (↑(m-1 : ℕ):ℝ)*(C n*w n 3)
  let Z2 := Z1 + w n 3
  obtain ⟨hd,ha,hb⟩ := height_split hn hl
  obtain ⟨hg,hc,hw⟩ := g_bounds hn
  obtain ⟨m₁,m₂,_,_,_,_⟩ := margins hn
  have hp : 0 < w n 3 := width_pos (by decide) (by omega)
  have hq := (base hn).1
  have H1 : offset n m T1 Z1 = co n 1 + thetaG n := by
    dsimp only [T1,Z1]
    rw [increase,ho,gain_long hn m]
  have H2 : offset n m T2 Z2 = co n 1 := by
    dsimp only [T2,Z2]
    rw [increase,H1,gain_two hn hm]
    ring
  have heq : Z2 = Z+littleZ n := by unfold Z2 Z1 littleZ;ring
  change Z + littleZ n ≤ l * (bigZ n + littleZ n) at he
  have hnz := (mul_pos hl (big_pos hn)).trans_le hz
  have d0 : defect n l * Z < 2*co n 1 := by
    rw [← hb]
    apply mul_lt_mul_of_pos_left _ hd
    unfold littleZ at he ⊢
    linarith
  have e1 : thetaG n < defect n l * Z1 := by
    rw [← ha]
    exact mul_lt_mul_of_pos_left (by unfold Z1;linarith) hd
  have d1 : defect n l * Z1 < 2*co n 1 := by
    rw [← hb]
    apply mul_lt_mul_of_pos_left _ hd
    unfold Z1
    unfold littleZ at he ⊢
    linarith
  have e2 : 0 < defect n l * Z2 := by
    exact mul_pos hd (by unfold Z2 Z1;linarith)
  obtain ⟨g₁,g₂⟩ := small_test d0 e1 d1 hg e2
  refine ⟨?_,?_,by rw [← heq];exact H2⟩
  · apply clear_of_pass
    rw [ho,H1,m₁]
    exact g₁
  · apply clear_of_pass
    rw [H1,H2,m₂]
    exact g₂

end Polygon.Transfer.Shear.Core.Arms
