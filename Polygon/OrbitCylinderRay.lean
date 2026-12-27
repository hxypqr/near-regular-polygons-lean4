import Polygon.OrbitCylinderBeam
import Polygon.OrbitCylinderTurns

/-! # The actual iterated reflections of the edges in a strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark Mirror.Cylinder
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def ray (i : Fin n) : ℕ → space n → Plane
  | 0, y => movedSide i y
  | s+1, y => beam i y (ray (i+1) s y)

lemma flip_edge (i j : Fin n) : -flip i (side j) = side (i+i-j) := by
  rw [side,side,map_sub,flip_vertex,flip_vertex,neg_sub,
    show i+i+1-(j+1)=i+i-j by abel,show i+i+1-j=i+i-j+1 by abel]

lemma ray_pair (hn : 5 ≤ n) (i : Fin n) (k : ℕ) :
    ray i (2*k) 0 = side i ∧ ray i (2*k+1) 0 = side (i-1) := by
  induction k generalizing i with
  | zero =>
    simp [ray,movedSide_eq,beam_base hn,flip_edge,show i+i-(i+1) = i-1 by abel]
  | succ k ih =>
    have h (j : Fin n) : ray j (2*(k+1)) 0 = side j := by
      rw [Nat.mul_succ,ray,beam_base hn,(ih (j+1)).2,flip_edge]
      congr 1
      abel
    exact ⟨h i,by rw [ray,beam_base hn,h,flip_edge,show i+i-(i+1) = i-1 by abel]⟩

omit [NeZero n] in
lemma turn_next (η : ZMod n → ℝ) (j : ZMod n) (s : ℕ) :
    turned η j (s+1) = 2*η j - turned η (j+1) s := by
  unfold turned
  rw [Finset.sum_range_succ',pow_succ]
  have hj (k : ℕ) : j+((k+1:ℕ):ZMod n) = j+1+k := by push_cast;ring
  simp only [hj, Nat.cast_zero, add_zero,pow_zero,one_mul,pow_succ,mul_neg_one,
    neg_mul,Finset.sum_neg_distrib]
  ring

lemma ray_deriv (hn : 5 ≤ n) (x : space n) (i : Fin n) (s : ℕ) :
    HasDerivAt (fun t : ℝ => ray i s (t • x))
      (lengthDiff (i+(s:Fin n)) x • ray i s 0 +
        turned (fun j => angleDiff (posIdx j) x) (ZMod.finEquiv n i) s • J (ray i s 0)) 0 := by
  induction s generalizing i with
  | zero =>
    have hi : posIdx (ZMod.finEquiv n i) = i := (ZMod.finEquiv n).symm_apply_apply i
    simp only [ray,turned, Finset.range_zero,Finset.sum_empty,Nat.cast_zero,add_zero,pow_zero,
      one_mul,mul_zero,zero_add,hi,show movedSide i 0 = side i by simp [movedSide_eq],
      delta_resolve (by omega : 3 ≤ n)]
    simpa only [movedSide_eq,map_smul,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (delta i x)).const_add (side i))
  | succ s ih =>
    have hb := beam_deriv hn i x (ih (i+1))
    rw [zero_smul,beamRate_eq hn, map_add,map_smul,map_smul,flip_J] at hb
    have hi : posIdx (ZMod.finEquiv n i) = i := (ZMod.finEquiv n).symm_apply_apply i
    rw [turn_next,hi,← map_one (ZMod.finEquiv n),← map_add,
      show i+((s+1:ℕ):Fin n) = i+1+(s:Fin n) by push_cast;abel,
      show ray i (s+1) 0 = -flip i (ray (i+1) s 0) by rw [ray,beam_base hn]]
    convert hb using 1 <;> first | rfl | (simp only [map_neg]; module)

end Polygon.Transfer.Shear.Core

