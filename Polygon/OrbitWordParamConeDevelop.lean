import Polygon.OrbitWordParamConeGeometry

/-! # Exact metric geometry of sampling points in reflected moving legs -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n]

/-- Unfold any point of the marked plane through an arbitrary reflection list. -/
def unfoldPoint (x : space n) : List (Fin n) → Plane → Plane
  | [] => id
  | i :: w => reflectSide i x ∘ unfoldPoint x w

lemma unfoldPoint_vertex (x : space n) (w : List (Fin n)) (j : Fin n) :
    unfoldPoint x w (point j x) = unfolded j w x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [unfoldPoint,unfolded,ih]

lemma unfoldPoint_append (x : space n) (w v : List (Fin n)) (p : Plane) :
    unfoldPoint x (w ++ v) p = unfoldPoint x w (unfoldPoint x v p) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [unfoldPoint,ih]

private lemma twice (x : space n) (i : Fin n) (p : Plane) :
    reflectSide i x (reflectSide i x p) = p := by
  have h : inner ℝ (movedSide i x) (reflectSide i x p - point i x) =
      inner ℝ (movedSide i x) (p - point i x) := by
    by_cases ht : movedSide i x = 0
    · simp [ht]
    rw [reflectSide,inner_sub_right,inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))]
    ring
  rw [reflectSide,h,reflectSide]
  module

private lemma distance (x : space n) (i : Fin n) (p q : Plane) :
    dist (reflectSide i x p) (reflectSide i x q) = dist p q := by
  have he : reflectSide i x p - reflectSide i x q =
      (2 * inner ℝ (movedSide i x) (p-q) / ‖movedSide i x‖^2) • movedSide i x - (p-q) := by
    simp only [reflectSide,inner_sub_right,div_eq_mul_inv]
    module
  rw [dist_eq_norm,dist_eq_norm,he]
  by_cases ht : movedSide i x = 0
  · simp [ht,norm_sub_rev]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,mul_pow,sq_abs]
  have hh := norm_ne_zero_iff.mpr ht
  field_simp
  ring

lemma unfoldPoint_dist (x : space n) (w : List (Fin n)) (p q : Plane) :
    dist (unfoldPoint x w p) q = dist p (unfoldPoint x w.reverse q) := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,unfoldPoint_append]
    change dist (reflectSide i x (unfoldPoint x w p)) q =
      dist p (unfoldPoint x w.reverse (reflectSide i x q))
    rw [← ih,← distance x i (unfoldPoint x w p) (reflectSide i x q),twice]

lemma unfoldPoint_cancel (x : space n) (w : List (Fin n)) (p : Plane) :
    unfoldPoint x w.reverse (unfoldPoint x w p) = p := by
  rw [← dist_eq_zero,unfoldPoint_dist,List.reverse_reverse,dist_self]

lemma unfoldPoint_affine (x : space n) (w : List (Fin n)) (p q : Plane) (a : ℝ) :
    unfoldPoint x w (p + a • (q-p)) =
      unfoldPoint x w p + a • (unfoldPoint x w q - unfoldPoint x w p) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [unfoldPoint,Function.comp_apply,ih,reflectSide,inner_add_right,inner_sub_right,
      real_inner_smul_right,div_eq_mul_inv]
    module

lemma approachRay_norm (l : Leg n) (x : space n) : ‖approachRay l x‖ = l.length x := by
  rw [approachRay,Leg.length,← dist_eq_norm,← dist_eq_norm,← unfoldPoint_vertex,
    unfoldPoint_dist,List.reverse_reverse,unfoldPoint_vertex,dist_comm]

def sampleOffset (v : Plane) (s y : ℝ) : Plane := (s/‖v‖) • v + (y/‖v‖) • J v

lemma norm_sampleOffset {v : Plane} (hv : 0 < ‖v‖) (s y : ℝ) :
    ‖sampleOffset v s y‖ = radiusAt s y := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_sqrt (by positivity),sampleOffset,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm (J v) v,J_inner_self,norm_smul,norm_smul,J_norm,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
    div_pow,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne'),
    div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne'),mul_zero,mul_zero,mul_zero,add_zero]

def samplingPoint (l : Leg n) (x : space n) (s y : ℝ) :=
  point l.start x + sampleOffset (departRay l x) s y

def reverseOffset (l : Leg n) (x : space n) (s y : ℝ) :=
  unfoldPoint x l.word.reverse (samplingPoint l x s y) - point l.finish x

lemma reverseOffset_norm {l : Leg n} {x : space n} (hl : 0 < l.length x) (s y : ℝ) :
    ‖reverseOffset l x s y‖ = radiusAt (l.length x - s) y := by
  rw [reverseOffset,← dist_eq_norm,unfoldPoint_dist,List.reverse_reverse,unfoldPoint_vertex,
    dist_eq_norm,samplingPoint]
  have hv : 0 < ‖departRay l x‖ := hl
  have he : sampleOffset (departRay l x) s y - (unfolded l.finish l.word x - point l.start x) =
      sampleOffset (departRay l x) (s - l.length x) y := by
    change sampleOffset (departRay l x) s y - departRay l x =
      sampleOffset (departRay l x) (s - ‖departRay l x‖) y
    rw [sampleOffset,sampleOffset,sub_div,div_self hv.ne',sub_smul,one_smul]
    abel
  rw [show point l.start x + sampleOffset (departRay l x) s y - unfolded l.finish l.word x =
      sampleOffset (departRay l x) s y - (unfolded l.finish l.word x - point l.start x) by abel,
    he,norm_sampleOffset hv,radiusAt,radiusAt,sub_sq_comm]

lemma reverseOffset_axis (l : Leg n) (x : space n) (s : ℝ) :
    reverseOffset l x s 0 = (1 - s/l.length x) • approachRay l x := by
  rw [reverseOffset,samplingPoint,sampleOffset,zero_div,zero_smul,add_zero]
  change unfoldPoint x l.word.reverse (point l.start x +
    (s/l.length x) • (unfolded l.finish l.word x - point l.start x)) - point l.finish x = _
  rw [unfoldPoint_affine,← unfoldPoint_vertex x l.word,unfoldPoint_cancel,
    unfoldPoint_vertex,approachRay]
  module


end Cone

end Polygon.Transfer.NormalForm
