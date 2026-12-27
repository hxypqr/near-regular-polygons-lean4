import Polygon.OrbitCylinderRay
import Polygon.OrbitShearPathIso

/-! # Telescoping the developed displacement for an arbitrary moving polygon -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def stairs (i : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | s+1 => i :: stairs (i+1) s

lemma beam_sum (i : Fin n) (y : space n) (p : ℕ → Plane) (s : ℕ) :
    beam i y (∑ k ∈ range s, p k) = ∑ k ∈ range s, beam i y (p k) := by
  induction s with
  | zero => simp [beam]
  | succ s ih =>
    rw [sum_range_succ,sum_range_succ,← ih]
    simp only [beam,inner_add_right,mul_add,add_div,add_smul]
    abel

lemma fixed_end (i : Fin n) (x : space n) :
    reflectSide i x (point (i+1) x) = point (i+1) x := by
  have he : point (i+1) x - point i x = movedSide i x := rfl
  rw [reflectSide,he,real_inner_self_eq_norm_sq]
  by_cases hv : movedSide i x = 0
  · rw [hv] at he ⊢
    simp [sub_eq_zero.mp he]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),← he]
  module

theorem telescope (i : Fin n) (s : ℕ) (y : space n) :
    Path.iso y (stairs i s) (point (i+(s:Fin n)+1) y) - point i y =
    ∑ k ∈ range (s+1), ray i k y := by
  induction s generalizing i with
  | zero =>
    rw [stairs,Path.iso, Nat.cast_zero,add_zero,sum_range_one,ray]
    rfl
  | succ s ih =>
    rw [stairs,Path.iso,show i+((s+1:ℕ):Fin n) = i+1+(s:Fin n) by push_cast;abel,
      sum_range_succ' (fun k => ray i k y)]
    change reflectSide i y _ - _ = _
    have hh := beam_sub i y (Path.iso y (stairs (i+1) s) (point (i+1+(s:Fin n)+1) y))
      (point (i+1) y)
    rw [fixed_end,ih,beam_sum] at hh
    simp only [ray]
    rw [← hh,show movedSide i y = point (i+1) y - point i y from rfl]
    exact (sub_add_sub_cancel _ _ _).symm

end Polygon.Transfer.Shear.Core

