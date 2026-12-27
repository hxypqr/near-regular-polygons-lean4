import Polygon.OrbitCylinderRay
import Polygon.OrbitShearAxes

/-! # Dot products with the total strip displacement -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

lemma split_strip {B : Type*} [AddCommMonoid B] (f : ℕ → B) (l : ℕ) :
    ∑ k ∈ range (2*l+1), f k =
      (∑ k ∈ range (l+1), f (2*k)) + ∑ k ∈ range l, f (2*k+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k => f (2*k)) (l+1), sum_range_succ (fun k => f (2*k+1)),Nat.mul_succ]
    ac_rfl

def displacement (i : Fin n) (l : ℕ) :=
  ((l:ℝ)+1) • side i + (l:ℝ) • side (i-1)

lemma total_base (hn : 5 ≤ n) (i : Fin n) (l : ℕ) :
    ∑ k ∈ range (2*l+1), ray i k 0 = displacement i l := by
  rw [split_strip (fun k => ray i k 0)]
  simp only [(fun k => (ray_pair hn i k).1), (fun k => (ray_pair hn i k).2),
    sum_const,card_range,displacement,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_succ]

lemma adjacent (hn : 5 ≤ n) (i : Fin n) :
    inner ℝ (side i) (side (i-1)) = cos (2*(π/n)) ∧
    inner ℝ (side (i-1)) (J (side i)) = -sin (2*(π/n)) ∧
    inner ℝ (side i) (J (side (i-1))) = sin (2*(π/n)) := by
  have hh := side_next hn (i-1)
  rw [sub_add_cancel] at hh
  have hj : inner ℝ (side (i-1)) (J (side (i-1))) = 0 := by rw [real_inner_comm,J_inner_self]
  rw [hh]
  simp [turn,rot_apply,map_add,map_smul,J_sq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,J_inner_self,J_norm,side_unit (by omega : 3 ≤ n),
    hj,Twist.angle]

lemma dot_even (hn : 5 ≤ n) (i : Fin n) (l : ℕ) (a b : ℝ) :
    inner ℝ (displacement i l) (a • side i + b • J (side i)) =
    (1+l*(1+cos (2*(π/n))))*a - l*sin (2*(π/n))*b := by
  obtain ⟨hc,hs,_⟩ := adjacent hn i
  rw [real_inner_comm] at hc
  have h : inner ℝ (side i) (J (side i)) = 0 := by rw [real_inner_comm,J_inner_self]
  simp only [displacement,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,side_unit (by omega : 3 ≤ n),h,hc,hs]
  ring

lemma dot_odd (hn : 5 ≤ n) (i : Fin n) (l : ℕ) (a b : ℝ) :
    inner ℝ (displacement i l) (a • side (i-1) + b • J (side (i-1))) =
    (cos (2*(π/n))+l*(1+cos (2*(π/n))))*a + ((l:ℝ)+1)*sin (2*(π/n))*b := by
  obtain ⟨hc,_,hs⟩ := adjacent hn i
  have h : inner ℝ (side (i-1)) (J (side (i-1))) = 0 := by rw [real_inner_comm,J_inner_self]
  simp only [displacement,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,side_unit (by omega : 3 ≤ n),h,hc,hs]
  ring

end Polygon.Transfer.Shear.Core

