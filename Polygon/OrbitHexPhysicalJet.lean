import Polygon.OrbitHexPhysicalVariation

/-! Finite first-order arithmetic along the word.  At a regular marked
side the squared direction length is one, so the quotient rule in a
reflection only involves scalar products. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

def rate (i : Label) (x : space 6) (p v : Plane) :=
  let u := side i
  let w := delta i x
  let q := p - vertex 6 i
  let z := v - read i x
  let a := 2 * inner ℝ u q
  let a' := 2 * (inner ℝ u z + inner ℝ w q) - a * (inner ℝ u w + inner ℝ w u)
  read i x + (a • w + a' • u) - z

def velocity (j : Label) (x : space 6) : Word → Plane
  | [] => read j x
  | i :: w => rate i x (run w (vertex 6 j)) (velocity j x w)

lemma point_deriv (i : Label) (x : space 6) :
    HasDerivAt (fun t : ℝ => point i (t • x)) (read i x) 0 := by
  simpa only [point,map_smul,one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (read i x)).const_add (vertex 6 i))

lemma edge_deriv (i : Label) (x : space 6) :
    HasDerivAt (fun t : ℝ => movedSide i (t • x)) (delta i x) 0 := by
  simpa only [movedSide_eq,map_smul,one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (delta i x)).const_add (side i))

lemma rate_correct (i : Label) (x : space 6) {p : ℝ → Plane} {v : Plane}
    (hp : HasDerivAt p v 0) :
    HasDerivAt (fun t : ℝ => reflectSide i (t • x) (p t)) (rate i x (p 0) v) 0 := by
  have hu := edge_deriv i x
  have hq := hp.sub (point_deriv i x)
  have ha := (hu.inner ℝ hq).const_mul 2
  have hd := hu.inner ℝ hu
  have hn : inner ℝ (movedSide i ((0:ℝ) • x)) (movedSide i ((0:ℝ) • x)) ≠ 0 := by
    rw [zero_smul,movedSide_zero,real_inner_self_eq_norm_sq,side_unit (by decide)]
    norm_num
  have h := ((point_deriv i x).add ((ha.div hd hn).smul hu)).sub hq
  simp only [Pi.div_apply,Pi.sub_apply,zero_smul,movedSide_zero,
    real_inner_self_eq_norm_sq,side_unit (by decide : 3 ≤ 6),point_zero,one_pow,mul_one,div_one] at h
  exact h

theorem velocity_correct (j : Label) (x : space 6) (w : Word) :
    HasDerivAt (fun t : ℝ => unfolded j w (t • x)) (velocity j x w) 0 := by
  induction w with
  | nil => exact point_deriv j x
  | cons i w ih =>
    have h := rate_correct i x ih
    rw [zero_smul,unfolded_eq] at h
    exact h

def scalar (i j : Label) (w : Word) (L : ℝ) (x : space 6) :=
  inner ℝ (run w (vertex 6 j) - vertex 6 i) (velocity j x w - read i x) / L

lemma scalar_correct (i j : Label) (w : Word) (L : ℝ) (x : space 6) :
    diff (arm i j w) L x = scalar i j w L x := by
  let F := fun z => unfolded j w z - point i z
  have hF : DifferentiableAt ℝ F 0 :=
    ((unfolded_smooth (by decide) j w).sub (point_smooth i)).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fun z => ‖F z‖ ^ 2) 0 := hF.norm_sq ℝ
  have hd : HasFDerivAt (fun z => ‖F z‖ ^ 2) (fderiv ℝ (fun z => ‖F z‖ ^ 2) 0)
      ((0:ℝ) • x) := by rw [zero_smul]; exact hG.hasFDerivAt
  have hfull := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  rw [one_smul] at hfull
  have hs := (velocity_correct j x w).sub (point_deriv i x)
  have h := hs.inner ℝ hs
  simp only [real_inner_self_eq_norm_sq] at h
  have he := hfull.unique h
  rw [Pi.sub_apply,zero_smul,unfolded_eq,point_zero,real_inner_comm (run w (vertex 6 j) - vertex 6 i)] at he
  rw [diff,_root_.smul_apply,smul_eq_mul]
  change (2 * L)⁻¹ * (fderiv ℝ (fun z => ‖F z‖ ^ 2) 0 x) = _
  rw [he,scalar,mul_inv_rev]
  ring

end Polygon.Hexagon.Physical

