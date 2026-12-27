import Polygon.OrbitBandTerminalTile

/-! # Differentiating a reflection list by a finite recursion at the regular table -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

/-- The derivative of a moving reflection, using that its initial wall has unit length. -/
def wallRate (i : Fin n) (x : space n) (p d : Plane) : Plane :=
  let u := side i
  let du := delta i x
  let v := p - vertex n i
  let dv := d - read i x
  let a := 2 * inner ℝ u v
  let da := 2 * (inner ℝ u dv + inner ℝ du v) - a * (2 * inner ℝ u du)
  read i x + (a • du + da • u) - dv

omit [NeZero n] in
lemma point_rate (i : Fin n) (x : space n) :
    HasDerivAt (fun t : ℝ => point i (t • x)) (read i x) 0 := by
  rw [show (fun t : ℝ => point i (t • x)) = endpoint x i from by
    funext t; simp [point,endpoint]]
  exact endpoint_first x i

lemma side_rate (i : Fin n) (x : space n) :
    HasDerivAt (fun t : ℝ => movedSide i (t • x)) (delta i x) 0 := by
  have hh : HasFDerivAt (movedSide i) (delta i) ((0:ℝ) • x) := by
    rw [zero_smul];exact movedSide_first i
  simpa [Function.comp_def] using hh.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).smul_const x)

theorem wall_rate (hn : 3 ≤ n) (i : Fin n) (x : space n) {p : ℝ → Plane} {d : Plane}
    (hp : HasDerivAt p d 0) :
    HasDerivAt (fun t : ℝ => reflectSide i (t • x) (p t)) (wallRate i x (p 0) d) 0 := by
  have ha := point_rate i x
  have hu := side_rate i x
  have hv := hp.sub ha
  have h₀ : ‖movedSide i ((0:ℝ) • x)‖^2 ≠ 0 := by
    rw [zero_smul,movedSide_zero,side_unit hn];norm_num
  have hc := ((hu.inner ℝ hv).const_mul 2).div hu.norm_sq h₀
  have he := (ha.add (hc.smul hu)).sub hv
  simp only [Pi.sub_apply,Pi.div_apply,zero_smul,movedSide_zero,side_unit hn,
    one_pow,mul_one,div_one,point_zero] at he
  exact he

def pathRate (x : space n) (j : Fin n) : List (Fin n) → Plane
  | [] => read j x
  | i :: l => wallRate i x (unfolded j l 0) (pathRate x j l)

theorem path_rate (hn : 3 ≤ n) (x : space n) (j : Fin n) (w : List (Fin n)) :
    HasDerivAt (fun t : ℝ => unfolded j w (t • x)) (pathRate x j w) 0 := by
  induction w with
  | nil => exact point_rate j x
  | cons i l ih =>
    have hh := wall_rate hn i x ih
    rw [zero_smul] at hh
    exact hh

def scalarRate (L : Leg n) (x : space n) :=
  inner ℝ (outgoing L) (pathRate x L.finish L.word - read L.start x)

theorem scalar_rate (hn : 3 ≤ n) (L : Leg n) (x : space n) :
    scalarRate L x = pairing L x := by
  have hm : ContDiffAt ℝ 2 (displacement L) 0 :=
    (unfolded_smooth hn L.finish L.word).sub (point_smooth L.start)
  have he := ((path_rate hn x L.finish L.word).sub (point_rate L.start x)).unique
    (along_line hm x)
  exact congrArg (inner ℝ (outgoing L)) he

end Polygon.Transfer.Shear.Core
