import Polygon.OrbitShearRayTable

/-! Reflection preserves points of the wall and reverses the normal
speed. Both identities hold on the moving marked polygon. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}

lemma reflect_line (i : Fin n) (x : space n) (p v : Plane) (t : ℝ) :
    reflectSide i x (line p v t) = line (reflectSide i x p) (reflect x i v) t := by
  have h : 2*inner ℝ (movedSide i x) (line p v t - point i x) / ‖movedSide i x‖^2 =
      2*inner ℝ (movedSide i x) (p - point i x) / ‖movedSide i x‖^2 +
        t*(2*inner ℝ (movedSide i x) v / ‖movedSide i x‖^2) := by
    rw [line,inner_sub_right,inner_sub_right,inner_add_right,real_inner_smul_right]
    ring
  rw [reflectSide,h,reflectSide]
  unfold line reflect
  module

lemma reflect_fixed {i : Fin n} {p : Plane} (hp : p ∈ edge x i) :
    reflectSide i x p = p := by
  obtain ⟨a,b,_,_,he,hp⟩ := hp
  have he' : p-point i x = b • movedSide i x := by
    rw [← hp,show movedSide i x = point (i+1) x-point i x from rfl,
      show a = 1-b by linarith]
    module
  by_cases h : movedSide i x = 0
  · rw [h,smul_zero,sub_eq_zero] at he'
    rw [he',reflectSide,h]
    simp
  have hh : 2*inner ℝ (movedSide i x) (p-point i x) / ‖movedSide i x‖^2 = 2*b := by
    rw [he',real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hne := norm_ne_zero_iff.mpr h
    field_simp
  rw [reflectSide,hh,← smul_smul,← he']
  module

lemma reflect_shift {i : Fin n} {p v : Plane} {s : ℝ} (x : space n)
    (he : line p v s ∈ edge x i) (t : ℝ) :
    reflectSide i x (line p v t) = line (line p v s) (reflect x i v) (t-s) := by
  have h : line p v t = line (line p v s) v (t-s) := by unfold line;module
  rw [h,reflect_line,reflect_fixed he]

namespace Arena
variable (H : Arena x K)
include H

lemma reflect_face (i : Fin n) (v : Plane) :
    face x i (reflect x i v) = -face x i v := by
  have h : face x i (movedSide i x) = 0 := by
    rw [show movedSide i x = point (i+1) x-point i x from rfl,map_sub,
      (H.ends i).1,(H.ends i).2,sub_self]
  rw [reflect,map_sub,map_smul,h,smul_zero,zero_sub]

lemma edge_strict {p v : Plane} (hp : p ∈ K.pts) {i : Fin n}
    (hne : p ∉ edge x i) (ha : ∃ t : ℝ, line p v t ∈ edge x i)
    (hv : 0 < face x i v) : face x i p < 1 := by
  obtain ⟨t,ht⟩ := ha
  have he := H.hit_eq ht
  rw [line,map_add,map_smul,smul_eq_mul] at he
  refine ((H.inside p).mp hp i).lt_of_ne fun h => ?_
  have hz : t*face x i v = 0 := by linarith
  have ht₀ := (mul_eq_zero.mp hz).resolve_right hv.ne'
  rw [ht₀,line,zero_smul,add_zero] at ht
  exact hne ht

end Arena
end Polygon.Transfer.Shear.Billiard
