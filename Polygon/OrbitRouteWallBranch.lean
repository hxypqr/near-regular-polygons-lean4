import Polygon.OrbitRouteWallParity
import Polygon.OrbitRouteCoordinates

/-! # Signed angular coordinates based on either incident wall -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real CornerRate Tangential Set OrbitMark Tail.Fan Cone
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {δ α r : ℝ} {x : Plane}

def baseAngle (δ : ℝ) (e : Bool) := if e then π-δ else 0

def normal (δ : ℝ) (e : Bool) (x : Plane) :=
  if e then face δ x else -face 0 x

def along (δ : ℝ) (e : Bool) (x : Plane) :=
  if e then tangent δ x else -tangent 0 x

def readAngle (δ : ℝ) (e : Bool) (x : Plane) :=
  baseAngle δ e + 2 * arctan (normal δ e x / (‖x‖ + along δ e x))

lemma cartesian (e : Bool) (hr : 0 < r) (hx : x = Sector.point α (r^2)) :
    ‖x‖ = r ∧ normal δ e x = r * sin (α-baseAngle δ e) ∧
      along δ e x = r * cos (α-baseAngle δ e) := by
  rw [hx]
  have hn : ‖Sector.point α (r^2)‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr.le).mp (Sector.point_norm _ (sq_nonneg _))
  refine ⟨hn,?_⟩
  cases e
  · simp only [normal,along,baseAngle,Bool.false_eq_true,if_false,sub_zero,
      Sector.face_point,point_tangent,zero_add,sqrt_sq hr.le,neg_neg,and_self]
  simp only [normal,along,baseAngle,if_true, Sector.face_point,point_tangent,sqrt_sq hr.le,
    show α-(π-δ) = δ+α-π by ring,sin_sub_pi,cos_sub_pi,mul_neg,and_self]

lemma read_point (e : Bool) (hr : 0 < r) (hx : x = Sector.point α (r^2))
    (ha : |α-baseAngle δ e| < π) :
    0 < ‖x‖+along δ e x ∧ readAngle δ e x = α := by
  let u := (α-baseAngle δ e)/2
  have hu : -(π/2) < u ∧ u < π/2 := by
    unfold u
    rw [abs_lt] at ha
    constructor <;> linarith
  have he : α-baseAngle δ e = 2*u := by unfold u;ring
  have hc := cos_pos_of_mem_Ioo hu
  obtain ⟨hn,hx,hy⟩ := cartesian (δ:=δ) e hr hx
  rw [he,sin_two_mul] at hx
  rw [he,cos_two_mul] at hy
  have hd : ‖x‖+along δ e x = r*2*cos u^2 := by rw [hn,hy];ring
  refine ⟨by rw [hd];positivity,?_⟩
  have ht : normal δ e x / (‖x‖+along δ e x) = tan u := by
    rw [hx,hd,tan_eq_sin_div_cos]
    field_simp
  rw [readAngle,ht,arctan_tan hu.1 hu.2]
  linarith

theorem read_sector (hd : δ ∈ Ioo (0:ℝ) π) (hx : x ∈ Sector.cone δ) (e : Bool) :
    0 < ‖x‖+along δ e x ∧ readAngle δ e x = Sector.azimuth x := by
  obtain ⟨hr,ha,he⟩ := Sector.azimuth_data hd hx
  apply read_point e hr he.symm
  rw [abs_lt]
  cases e <;> simp only [baseAngle,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith [ha.1,ha.2,hd.1]

lemma read_smooth (e : Bool) (hx : x ≠ 0) (hd : 0 < ‖x‖+along δ e x) :
    ContDiffAt ℝ ∞ (readAngle δ e) x := by
  have hn : ContDiffAt ℝ ∞ (normal δ e) x := by
    cases e
    · exact (face 0).toContinuousLinearMap.contDiff.contDiffAt.neg
    exact (face δ).toContinuousLinearMap.contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ (along δ e) x := by
    cases e
    · exact (tangent 0).toContinuousLinearMap.contDiff.contDiffAt.neg
    exact (tangent δ).toContinuousLinearMap.contDiff.contDiffAt
  exact contDiffAt_const.add (contDiffAt_const.mul
    (Real.contDiff_arctan.contDiffAt.comp x (hn.div ((contDiffAt_norm ℝ hx).add ht) hd.ne')))

end Polygon.Transfer.NormalForm.Sectors.Wall
