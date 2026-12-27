import Polygon.OrbitArmSideWalk
import Polygon.OrbitArmChordWalk
import Polygon.OrbitArmInterceptSlope

/-! # Full terminal frames for the two physical reflection lists -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n a b : ℕ} [NeZero n]

theorem chord_track (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ, T+co n 1 = steep n (4*n*a) ((2*n*b:ℕ):ℝ)*X n true b ∧
      Track (vertex n 0) (axis true (0:Fin n)) (-1) (steep n (4*n*a) ((2*n*b:ℕ):ℝ))
        (X n true b) (Arms.chord (n:=n) a b) 1 1 1 T (X n true b) := by
  have hn' : 0 < n := by omega
  have hh := chord_walk hn (cycle hn ha) (show 0 < 2*n*b by positivity) (by simp)
  rw [chord_X hn]
  simpa only [Arms.chord,show ((2*n*b:ℕ):Fin n) = 0 by simp,mul_zero,sub_zero] using hh

theorem side_track (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    ∃ T : ℝ, T+1/2 = gentle n (4*n*a) ((2*n*b:ℕ):ℝ)*X n false b ∧
      Track (vertex n 0) (axis false (0:Fin n)) 1 (gentle n (4*n*a) ((2*n*b:ℕ):ℝ))
        (X n false b) (Arms.side (n:=n) a b) 0 0 (-1) T (X n false b) := by
  have hn' : 0 < n := by omega
  have hh := side_walk hn (cycle hn ha) (show 0 < 2*n*b by positivity)
  rw [side_X]
  simpa only [Arms.side,show ((2*n*b:ℕ):Fin n) = 0 by simp,mul_zero] using hh

end Polygon.Transfer.Shear.Core.Arms
