import Polygon.OrbitArmInterceptEnds
import Polygon.OrbitArmBlocks
import Polygon.OrbitShearFit

/-! # The slopes of the two constructed rays equal the shear parameters -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
variable {n a b : ℕ}

lemma side_X (n b : ℕ) : X n false b = ((2*n*b:ℕ):ℝ) * w n 2 := by
  simp [X,sx,turns,w_two]

lemma chord_X (hn : 5 ≤ n) (b : ℕ) : X n true b = chordX n ((2*n*b:ℕ):ℝ) := by
  have hc : C n*w n 2 = 2*co n 1^2 := by
    rw [w_double]
    linear_combination 2*co n 1 * cot_first hn
  rw [(shear_xy hn true b).1,chordX,height_sum]
  simp only [q,if_true,tilt,Closing.scale,← co_one,← w_two,
    show cot (π/n) = C n by rfl,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination 8*n*b*co n 1*w n 2 * hc

lemma side_Y (hn : 5 ≤ n) (b : ℕ) : Y n false b = 1+C n * X n false b := by
  have hh := slope_coordinate hn b
  change (2*C n)*sx n b = _ at hh
  change sy n b = 1+C n*sx n b
  linarith

lemma chord_Y (hn : 5 ≤ n) (b : ℕ) : Y n true b = 2*co n 1 - cot2 n * X n true b := by
  obtain ⟨hx,hy⟩ := shear_xy hn true b
  rw [hx,hy]
  have hp := (Twist.trig_pos hn).2.2.1
  simp only [q,if_true,tilt,co_one,cot2,cot_eq_cos_div_sin]
  field_simp

lemma side_slope (hn : 5 ≤ n) (a : ℕ) (hb : 0 < b) :
    gentle n (4*n*a) ((2*n*b:ℕ):ℝ) * X n false b = outerY n false a b := by
  rw [outerY,side_Y hn,gentle,← side_X,add_mul,div_mul_cancel₀ _ (show X n false b ≠ 0 from (sx_pos hn hb).ne')]
  simp only [Closing.scale,Nat.cast_mul,Nat.cast_ofNat,show cot (π/n) = C n by rfl]
  ring

lemma chord_slope (hn : 5 ≤ n) (a : ℕ) (hb : 0 < b) :
    steep n (4*n*a) ((2*n*b:ℕ):ℝ) * X n true b = outerY n true a b := by
  have hp : 0 < X n true b := by
    rw [chord_X hn,chordX]
    have : 0 < n := by omega
    exact mul_pos (by positivity)
      (add_pos (big_pos hn) (little_pos hn))
  rw [outerY,chord_Y hn,steep,defect,← chord_X hn,add_mul,div_mul_cancel₀ _ hp.ne']
  simp only [Closing.scale,Nat.cast_mul,Nat.cast_ofNat,show cot (π/n) = C n by rfl]
  ring

end Polygon.Transfer.Shear.Core.Arms
