import Polygon.OrbitArmBlocks

/-! # Long blocks with four rows -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n m : ℕ} {T Z l : ℝ}

theorem large_gates (hn : 5 ≤ n) (hm : 0 < m) (hl : 0 < l)
    (ho : offset n m T Z = co n 1)
    (hz : 0 ≤ Z) (he : Z+bigZ n ≤ l*bigZ n) :
    ClearRow n (steep n m l) (-1) 1 (m-1) 1 1
      T Z ∧
    ClearRow n (steep n m l) (-1) 3 m (-1) 1
      (T + (↑(m-1 : ℕ):ℝ)*(C n*w n 1)) (Z + w n 1) ∧
    ClearRow n (steep n m l) (-1) 5 (if n = 5 then 1 else m-1) (-1) (-1)
      ((T + (↑(m-1 : ℕ):ℝ)*(C n*w n 1)) + (↑m:ℝ)*(C n*w n 3)) ((Z + w n 1) + w n 3) ∧
    ClearRow n (steep n m l) (-1) 3 m 1 (-1)
      (((T + (↑(m-1 : ℕ):ℝ)*(C n*w n 1)) + (↑m:ℝ)*(C n*w n 3)) + (↑(if n = 5 then 1 else m-1):ℝ)*(C n*w n 5)) (((Z + w n 1) + w n 3) + w n 5) ∧
    offset n m ((((T + (↑(m-1 : ℕ):ℝ)*(C n*w n 1)) + (↑m:ℝ)*(C n*w n 3)) + (↑(if n = 5 then 1 else m-1):ℝ)*(C n*w n 5)) + (↑m:ℝ)*(C n*w n 3))
      (Z+bigZ n) = co n 1 := by
  let T1 := T + (↑(m-1 : ℕ):ℝ)*(C n*w n 1)
  let Z1 := Z + w n 1
  let T2 := T1 + (↑m:ℝ)*(C n*w n 3)
  let Z2 := Z1 + w n 3
  let T3 := T2 + (↑(if n = 5 then 1 else m-1):ℝ)*(C n*w n 5)
  let Z3 := Z2 + w n 5
  let T4 := T3 + (↑m:ℝ)*(C n*w n 3)
  let Z4 := Z3 + w n 3
  obtain ⟨hd,ha,hb⟩ := height_split hn hl
  obtain ⟨hg,hc,hw⟩ := g_bounds hn
  obtain ⟨m₁,m₂,m₃,m₄,_,_⟩ := margins hn
  have hp : 0 < w n 3 := width_pos (by decide) (by omega)
  have hq := (base hn).1
  have ht := w_five hn
  have H1 : offset n m T1 Z1 = thetaG n - co n 1 := by
    dsimp only [T1,Z1]
    rw [increase,ho,gain_one hn hm]
    ring
  have H2 : offset n m T2 Z2 = cap n := by
    dsimp only [T2,Z2]
    rw [increase,H1,gain_three hn m]
    ring
  have H3 : offset n m T3 Z3 = thetaG n - cap n := by
    dsimp only [T3,Z3]
    rw [increase,H2,gain_five hn hm]
    ring
  have H4 : offset n m T4 Z4 = co n 1 := by
    dsimp only [T4,Z4]
    rw [increase,H3,gain_three hn m]
    ring
  have heq : Z4 = Z+bigZ n := by unfold Z4 Z3 Z2 Z1 bigZ;ring
  have d0 : defect n l * Z < thetaG n := by
    rw [← ha]
    apply mul_lt_mul_of_pos_left _ hd
    unfold bigZ at he ⊢
    linarith
  have e1 : 0 < defect n l * Z1 := by
    exact mul_pos hd (by unfold Z1;linarith)
  have d1 : defect n l * Z1 < thetaG n := by
    rw [← ha]
    apply mul_lt_mul_of_pos_left _ hd
    unfold Z1
    unfold bigZ at he ⊢
    linarith
  have e2 : 0 < defect n l * Z2 := by
    exact mul_pos hd (by unfold Z2 Z1;linarith)
  have d2 : defect n l * Z2 < thetaG n := by
    rw [← ha]
    apply mul_lt_mul_of_pos_left _ hd
    unfold Z2 Z1
    unfold bigZ at he ⊢
    linarith
  have e3 : 0 < defect n l * Z3 := by
    exact mul_pos hd (by unfold Z3 Z2 Z1;linarith)
  have d3 : defect n l * Z3 < thetaG n := by
    rw [← ha]
    apply mul_lt_mul_of_pos_left _ hd
    unfold Z3 Z2 Z1
    unfold bigZ at he ⊢
    linarith
  have e4 : 0 < defect n l * Z4 := by
    exact mul_pos hd (by unfold Z4 Z3 Z2 Z1;linarith)
  obtain ⟨g₁,g₂,g₃,g₄⟩ := large_test hc hw d0 e1 d1 e2 d2 e3 d3 e4
  refine ⟨?_,?_,?_,?_,by rw [← heq];exact H4⟩
  · apply clear_of_pass
    rw [ho,H1,m₁]
    exact g₁
  · apply clear_of_pass
    rw [H1,H2,m₂,m₃]
    exact g₂
  · apply clear_of_pass
    rw [H2,H3,m₄]
    exact g₃
  · apply clear_of_pass
    rw [H3,H4,m₃,m₂]
    exact g₄

end Polygon.Transfer.Shear.Core.Arms
