import Polygon.OrbitShearCoreSpan

/-! # Scalar data of the developed rows -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real

def C (n : ℕ) := cot (Twist.angle n)
def w (n h : ℕ) := sin (h * Twist.angle n)
def co (n h : ℕ) := cos (h * Twist.angle n)
def margin (n h : ℕ) (S o : ℝ) := (C n * w n h - S * o * co n h) / 2

end Polygon.Transfer.Shear.Core.Arms
