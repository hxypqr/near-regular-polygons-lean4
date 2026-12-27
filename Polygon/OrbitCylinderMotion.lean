import Polygon.OrbitCylinderStairs
import Polygon.OrbitCylinderDots
import Polygon.OrbitCylinderProjection

/-! # From the genuine moving strip to its scalar first variation -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark Mirror.Cylinder Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def raySpeed (i : Fin n) (x : space n) (k : ℕ) :=
  lengthDiff (i+(k:Fin n)) x • ray i k 0 +
    turned (fun j => angleDiff (posIdx j) x) (ZMod.finEquiv n i) k • J (ray i k 0)

theorem stairs_deriv (hn : 5 ≤ n) (i : Fin n) (x : space n) (s : ℕ) :
    HasDerivAt (fun t : ℝ => Path.iso (t • x) (stairs i s)
      (point (i+(s:Fin n)+1) (t • x)) - point i (t • x))
      (∑ k ∈ range (s+1), raySpeed i x k) 0 := by
  simp_rw [telescope]
  exact HasDerivAt.fun_sum fun k _ => ray_deriv hn x i k

lemma pos_index (i : Fin n) (k : ℕ) :
    posIdx (ZMod.finEquiv n i + (k:ZMod n)) = i+(k:Fin n) := by
  rw [posIdx,map_add,map_natCast,RingEquiv.symm_apply_apply]

theorem stairs_project (hn : 5 ≤ n) (h₃ : 3 ≤ n) (i : Fin n) (x : space n) (l : ℕ) :
    inner ℝ (displacement i l) (∑ k ∈ range (2*l+1), raySpeed i x k) =
    projection (mirrorEdges h₃) x (ZMod.finEquiv n i) (π/n) l := by
  rw [split_strip,inner_add_right,inner_sum,inner_sum,projection]
  congr 1
  · refine sum_congr rfl (fun k _ => ?_)
    rw [raySpeed,(ray_pair hn i k).1,dot_even hn]
    change _ = _ * lengthDiff (posIdx _) x - _ * turned _ _ _
    rw [← pos_index i (2*k), Nat.cast_mul,Nat.cast_ofNat]
    rfl
  · refine sum_congr rfl (fun k _ => ?_)
    rw [raySpeed,(ray_pair hn i k).2,dot_odd hn]
    change _ = _ * lengthDiff (posIdx _) x + _ * turned _ _ _
    rw [← pos_index i (2*k+1), Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      show ZMod.finEquiv n i + (2*(k:ZMod n)+1) = ZMod.finEquiv n i+1+2*(k:ZMod n) by ring]
    rfl

end Polygon.Transfer.Shear.Core

