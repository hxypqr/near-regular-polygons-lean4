import Polygon.OrbitShearCoreMirror

/-! # Differentiating a single reflection in its moving edge frame -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark
variable {n : ℕ} [NeZero n]

def beam (i : Fin n) (y : space n) (p : Plane) :=
  let u := movedSide i y
  (2 * inner ℝ u p / inner ℝ u u) • u - p

lemma beam_sub (i : Fin n) (y : space n) (p q : Plane) :
    reflectSide i y p - reflectSide i y q = beam i y (p-q) := by
  rw [bounce_reflect,bounce_reflect]
  have h : movedSide i y = point (i+1) y - point i y := rfl
  have he : inner ℝ (movedSide i y) (movedSide i y) = ‖movedSide i y‖^2 :=
    real_inner_self_eq_norm_sq _
  unfold beam
  dsimp only
  rw [he,h]
  simp only [bounce,inner_sub_right,
    mul_sub,sub_div,sub_smul]
  abel

lemma beam_base (hn : 5 ≤ n) (i : Fin n) (p : Plane) :
    beam i 0 p = -flip i p := by
  rw [beam,axis_reflection hn]
  simp [movedSide_eq,side_unit (by omega : 3 ≤ n),neg_sub]

def beamRate (u w p v : Plane) :=
  let a := 2 * inner ℝ u p
  let da := 2 * (inner ℝ u v + inner ℝ w p) - a * (inner ℝ u w + inner ℝ w u)
  (a • w + da • u) - v

lemma beam_deriv (hn : 5 ≤ n) (i : Fin n) (x : space n) {p : ℝ → Plane} {v : Plane}
    (hp : HasDerivAt p v 0) :
    HasDerivAt (fun t : ℝ => beam i (t • x) (p t)) (beamRate (side i) (delta i x) (p 0) v) 0 := by
  have hu : HasDerivAt (fun t : ℝ => movedSide i (t • x)) (delta i x) 0 := by
    simpa only [movedSide_eq,map_smul,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (delta i x)).const_add (side i))
  have hd := hu.inner ℝ hu
  have ha := (hu.inner ℝ hp).const_mul 2
  have hh : movedSide i ((0:ℝ) • x) = side i := by simp [movedSide_eq]
  have hx : inner ℝ (movedSide i ((0:ℝ) • x)) (movedSide i ((0:ℝ) • x)) = 1 := by
    rw [hh,real_inner_self_eq_norm_sq,side_unit (by omega),one_pow]
  have h := ((ha.div hd (hx.trans_ne one_ne_zero)).smul hu).sub hp
  rw [hh] at hx
  simp only [Pi.div_apply,hx,hh,one_pow,mul_one,div_one] at h
  exact h

lemma beamRate_eq (hn : 5 ≤ n) (i : Fin n) (x : space n) (p v : Plane) :
    beamRate (side i) (delta i x) p v =
      -flip i v + (2 * angleDiff i x) • J (-flip i p) := by
  have he := congrArg J (resolve_frame (side i) p)
  rw [side_unit (by omega),one_pow,one_smul,map_add,map_smul,map_smul,J_sq] at he
  have h₁ : inner ℝ (side i) (J (side i)) = 0 := by rw [real_inner_comm,J_inner_self]
  rw [axis_reflection hn,axis_reflection hn,← delta_resolve (by omega : 3 ≤ n) i x]
  simp only [beamRate,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,side_unit (by omega : 3 ≤ n),J_inner_self,h₁,map_neg,map_sub,
    map_smul,← he]
  module

end Polygon.Transfer.Shear.Core

