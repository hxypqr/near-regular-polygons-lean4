import Polygon.OrbitSquareWeightLimit
import Polygon.OrbitSquareNormalize
import Polygon.OrbitSquareCoordLinear

/-! # Leading profiles on the weighted curves in the side axes -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Physical

def stretchAxis (x : Params) := c * x 2
def shearAxis (x : Params) := -2*c*x 1
def bendX (x : Params) := -c * (x 3 + x 4)
def bendY (x : Params) := c * (x 3 - x 4)
def diagProfile (B L : ℝ) (x : Params) :=
  (B*stretchAxis x + L*(bendX x^2-bendY x^2))^2
def crossProfile (D T : ℝ) (x : Params) :=
  (D*shearAxis x + T*bendX x*bendY x)^2
def evenProfile (B L C : ℝ) (x : Params) :=
  diagProfile B L x + (C*(bendX x^2+bendY x^2))^2
def oddProfile (B L D T : ℝ) (x : Params) :=
  diagProfile B L x + crossProfile D T x

lemma bend_diff (x : Params) : bendX x^2-bendY x^2 = 8*x 3*x 4 := by
  unfold bendX bendY
  rw [mul_pow,mul_pow, neg_sq,c_sq]
  ring

lemma bend_sum (x : Params) : bendX x^2+bendY x^2 = 4*w x := by
  unfold bendX bendY w
  rw [mul_pow,mul_pow,neg_sq,c_sq]
  ring

lemma bend_prod (x : Params) : bendX x * bendY x = -2*d x := by
  unfold bendX bendY d
  linear_combination (x 4 ^ 2 - x 3 ^ 2) * c_sq

set_option maxHeartbeats 1000000 in
lemma even_profile (B L C : ℝ) (x : Params) :
    evenProfile B L C x = high (transition (diagVec B L)) x + 16*(L^2+C^2)*w x^2 := by
  rw [evenProfile,diagProfile,bend_diff,bend_sum]
  simp +decide [stretchAxis,high,d,w,transition,diagVec,unit]
  linear_combination (B^2*x 2^2)*c_sq

set_option maxHeartbeats 1000000 in
lemma odd_profile (B L D T : ℝ) (x : Params) :
    oddProfile B L D T x =
      high (transition (diagVec B L + crossVec D T)) x + 16*L^2*w x^2 := by
  rw [oddProfile,diagProfile,crossProfile,bend_diff,mul_assoc T, bend_prod]
  simp +decide [stretchAxis,shearAxis,high,d,w,transition,diagVec,crossVec,unit]
  linear_combination (B^2*x 2^2+4*D^2*x 1^2)*c_sq

end Polygon.OrbitFactor.Quad.Weighted
