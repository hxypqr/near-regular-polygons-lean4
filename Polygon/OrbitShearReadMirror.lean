import Polygon.OrbitShearRecutTiling

/-! # Reversing the vertical sign while keeping the same physical start -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark DihedralGroup RegularTiles
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def exchange (i : Fin n) (j : ℕ) : DihedralGroup n :=
  sr (ZMod.finEquiv n (-(i+i+(j:Fin n))))

lemma exchange_vertex (i k : Fin n) (j : ℕ) :
    ortho (exchange i j) (vertex n k) = vertex n (i+i+(j:Fin n)-k) := by
  rw [ortho_vertex]
  congr 1
  simp only [exchange,perm,Equiv.trans_apply,Equiv.coe_addLeft,Equiv.neg_apply,posIdx,
    RingEquiv.symm_apply_apply]
  abel

lemma exchange_J (i : Fin n) (j : ℕ) (p : Plane) :
    ortho (exchange i j) (J p) = -J (ortho (exchange i j) p) := by
  simp only [exchange,ortho,LinearIsometryEquiv.trans_apply,shift_J,reflection_J]

lemma exchange_up (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    ortho (exchange i j) (up i j) = -(up i j) := by
  have hs : ortho (exchange i j) (side i) = -side (i-1+(j:Fin n)) := by
    rw [side,side,map_sub,exchange_vertex,exchange_vertex,neg_sub,
      show i+i+(j:Fin n)-(i+1) = i-1+(j:Fin n) by abel,
      show i+i+(j:Fin n)-i = (i-1+(j:Fin n))+1 by abel]
  let t := ((j:ℝ)-1)*(π/n)
  have ht : side (i-1+(j:Fin n)) = turn (2*t) (side i) := by
    have hh := side_next hn (i-1)
    rw [sub_add_cancel] at hh
    rw [Core.side_n hn,hh,turn_comp]
    unfold t Twist.angle
    congr 1
    ring
  change ortho _ (turn t _) = -turn t _
  have he : ortho (exchange i j) (turn t (side i)) =
      turn (-t) (ortho (exchange i j) (side i)) := by
    simp only [turn,rot_apply,cos_neg,sin_neg,map_add,map_smul,exchange_J,neg_smul,smul_neg]
  rw [he,hs,ht,map_neg,turn_comp,show -t+2*t=t by ring]

end Polygon.Transfer.Shear.Axis.Strips.Scan

