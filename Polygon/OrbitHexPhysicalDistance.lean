import Polygon.OrbitHexPhysicalLegs

/-! Removing a seam or reversing a word preserves the distance for every
marked polygon, so it also preserves all its variations. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ}

lemma reflect_flip (i : Label) (x : space 6) (p q : Plane) :
    ‖reflectSide i x p - q‖ = ‖reflectSide i x q - p‖ := by
  let v := movedSide i x
  let a := p - point i x
  let b := q - point i x
  have hp : reflectSide i x p - q =
      (2*inner ℝ v a/‖v‖^2) • v - (a+b) := by
    unfold v a b reflectSide
    abel
  have hq : reflectSide i x q - p =
      (2*inner ℝ v b/‖v‖^2) • v - (a+b) := by
    unfold v a b reflectSide
    abel
  rw [hp,hq]
  by_cases hv : v = 0
  · simp [hv]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_left,inner_add_right]
  have hn := norm_ne_zero_iff.mpr hv
  field_simp
  ring

lemma reflect_start (i : Label) (x : space 6) : reflectSide i x (point i x) = point i x := by
  simp [reflectSide]

lemma reflect_finish (i : Label) (x : space 6) :
    reflectSide i x (point (i+1) x) = point (i+1) x := by
  have he : point (i+1) x - point i x = movedSide i x := rfl
  rw [reflectSide,he,real_inner_self_eq_norm_sq]
  by_cases hv : movedSide i x = 0
  · rw [hv] at he ⊢
    simp [sub_eq_zero.mp he]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),← he]
  module

def develop (x : space 6) : Word → Plane → Plane
  | [] => id
  | i :: w => fun p => reflectSide i x (develop x w p)

lemma develop_append (x : space 6) (u v : Word) (p : Plane) :
    develop x (u++v) p = develop x u (develop x v p) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,develop,ih]

lemma develop_rev (x : space 6) (w : Word) (p q : Plane) :
    ‖develop x w p - q‖ = ‖develop x w.reverse q - p‖ := by
  induction w generalizing p q with
  | nil => exact norm_sub_rev _ _
  | cons i w ih =>
    simp only [develop,List.reverse_cons,develop_append,id_eq]
    rw [reflect_flip,norm_sub_rev,ih]

lemma developed (x : space 6) (j : Label) (w : Word) :
    unfolded j w x = develop x w (point j x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [unfolded,develop,ih]

def arm (i j : Label) (w : Word) (x : space 6) := ‖unfolded j w x - point i x‖

lemma arm_reverse (i j : Label) (w : Word) : arm i j w = arm j i w.reverse := by
  funext x
  rw [arm,arm,developed,developed,develop_rev]

lemma arm_tail {w : Word} {i j k : Label} (hw : w = k :: w.tail)
    (hk : ∀ x : space 6, reflectSide k x (point i x) = point i x) :
    arm i j w = arm i j w.tail := by
  funext x
  conv_lhs => rw [hw,arm]; simp only [unfolded]
  rw [reflect_flip,hk,norm_sub_rev]
  rfl

lemma side01 (hb : 0 < b) : arm 0 1 (aux01 b) = (leg01 hb).length :=
  arm_tail (aux01_head hb) (reflect_start 0)

lemma side12 (hb : 0 < b) : arm 1 2 (aux12 b) = (leg12 hb).length :=
  arm_tail (aux12_head hb) (reflect_start 1)

def lastArm (b : ℕ) (o : Bool) := if o then arm 0 2 (aux02 b) else arm 2 0 (auxAlt b)

lemma side20 (hb : 0 < b) (o : Bool) : lastArm b o = (leg20 hb o).length := by
  cases o
  · change arm 2 0 (auxAlt b) = _
    exact arm_tail (auxAlt_head hb) (reflect_finish 1)
  · change arm 0 2 (aux02 b) = _
    rw [arm_tail (aux02_head hb) (reflect_start 0),arm_reverse]
    rfl

end Polygon.Hexagon.Physical

