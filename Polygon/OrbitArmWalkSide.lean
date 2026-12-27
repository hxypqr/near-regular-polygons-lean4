import Polygon.OrbitArmCycle
import Polygon.OrbitArmInterceptRow
import Polygon.OrbitArmInterceptEnds

/-! # Each period of the side starts after the preceding seam -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n m : ℕ} [NeZero n] {T Z X l : ℝ} {b e : Plane} {p : List (Fin n)} {i : Fin n}

theorem Track.side_long (hn : 5 ≤ n) (H : Cycle n m) (hl : 0 < l)
    (hz : 0 ≤ Z) (he : Z+w n 2 ≤ l*w n 2)
    (a : Track b e 1 (gentle n m l) X p i 2 1 (sideT n m Z) Z) :
    Track b e 1 (gentle n m l) X (p ++ Arms.row i 2 (m+1))
      (i+1) 0 (-1) (sideT n m (Z+w n 2)) (Z+w n 2) := by
  have g := side_gate hn hl hz he m
  have h := a.row (r:=m+1) (d:=1) (k:=0) hn (by omega) (.inr (by omega)) rfl
    (.inl ⟨rfl,by rw [Nat.add_sub_cancel,H.even,one_mul]⟩)
    (by rw [Nat.add_sub_cancel,H.even,one_mul];exact g)
  rw [Nat.add_sub_cancel,H.aligned,zero_mul,add_zero,Nat.cast_one,
    pow_succ,H.even,one_mul,mul_one,side_next] at h
  exact h

theorem Track.side_seam (hn : 5 ≤ n) (hl : 0 < l) (hz : 0 < Z) (he : Z < l*w n 2)
    (a : Track b e 1 (gentle n m l) X p i 0 (-1) (sideT n m Z) Z) :
    Track b e 1 (gentle n m l) X (p ++ [i]) (i+1) 2 1 (sideT n m Z) Z := by
  have g := Arms.side_seam hn hl hz he m
  have h := a.row (r:=1) (d:=1) (k:=2) hn Nat.zero_lt_one (.inl rfl) rfl
    (.inr ⟨rfl,by norm_num⟩) (by simpa [ClearRow] using g)
  simpa [w,Arms.row] using h

end Polygon.Transfer.Shear.Core.Arms
