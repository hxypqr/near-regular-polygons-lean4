import Polygon.OrbitSpatialRadialSpeed
import Polygon.OrbitHexWaveSommerfeldRadialBound
import Polygon.OrbitWordParamConeRadialDistance

/-! # Geometric meaning of the radial quadratic coefficients -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open CornerRate.Sector.Radial

def coneLeg (r s a : ℝ) : Coeff := (r^2,r*s*a,s^2)
def flatLeg (c y b : Plane) : Coeff :=
  (‖y-c‖^2,inner ℝ (y-c) (c-b),‖c-b‖^2)

lemma distance_cone (r s a u : ℝ) :
    distanceAt (coneLeg r s a) u = chord (exp u*r) s a := by
  unfold distanceAt squareAt coneLeg chord
  congr 1
  dsimp
  ring

lemma square_flat (c y b : Plane) (u : ℝ) :
    squareAt (flatLeg c y b) u = dist (point c y u) b ^ 2 := by
  rw [dist_eq_norm,point,show c + exp u • (y-c) - b = exp u • (y-c) + (c-b) by abel,
    norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos u)]
  simp only [squareAt,flatLeg]
  ring

lemma distance_flat (c y b : Plane) (u : ℝ) :
    distanceAt (flatLeg c y b) u = dist (point c y u) b := by
  rw [distanceAt,square_flat,sqrt_sq dist_nonneg]

lemma speed_cone {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    speed (coneLeg r s 1) 0 = r := by
  rw [speed,distance_cone,exp_zero,one_mul,chord_one hr hs,div_eq_iff (add_pos hr hs).ne']
  simp only [coneLeg]
  ring

end Polygon.Transfer.NormalForm.Sectors.Radial

