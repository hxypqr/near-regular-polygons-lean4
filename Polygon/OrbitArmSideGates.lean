import Polygon.OrbitArmBlocks

/-! # The long side row and its intervening vertical wall -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real
variable {n m : ℕ} {T Z l : ℝ}

def sideT (n m : ℕ) (Z : ℝ) := 1/2 + ((m:ℝ)+1)*C n*Z

lemma side_next (n m : ℕ) (Z : ℝ) :
    sideT n m Z + (↑(m+1 : ℕ):ℝ)*(C n*w n 2) = sideT n m (Z+w n 2) := by
  rw [sideT,sideT,Nat.cast_succ]
  ring

lemma side_offset (n m : ℕ) (Z l : ℝ) :
    sideT n m Z - gentle n m l*Z = 1/2 - Z/(l*w n 2) := by
  unfold sideT gentle
  ring

lemma side_gate (hn : 5 ≤ n) (hl : 0 < l) (hz : 0 ≤ Z)
    (he : Z+w n 2 ≤ l*w n 2) (m : ℕ) :
    ClearRow n (gentle n m l) 1 2 (m+1) 1 1 (sideT n m Z) Z := by
  have hp := (base hn).2.1
  have hd := mul_pos hl hp
  rw [ClearRow,side_next,side_offset,side_offset,(margins hn).2.2.2.2.1]
  exact side_test ((div_lt_one hd).mpr (by linarith)) (div_pos (by linarith) hd)

lemma side_seam (hn : 5 ≤ n) (hl : 0 < l) (hz : 0 < Z)
    (he : Z < l*w n 2) (m : ℕ) :
    ClearRow n (gentle n m l) 1 0 1 (-1) (-1) (sideT n m Z) Z := by
  have hd := mul_pos hl (base hn).2.1
  have h₀ : w n 0 = 0 := by simp [w]
  rw [ClearRow,h₀,mul_zero,mul_zero,add_zero,add_zero,side_offset,(margins hn).2.2.2.2.2]
  exact side_test ((div_lt_one hd).mpr he) (div_pos hz hd)

end Polygon.Transfer.Shear.Core.Arms
