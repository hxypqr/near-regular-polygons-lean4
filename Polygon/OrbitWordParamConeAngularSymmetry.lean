import Polygon.OrbitWordParamConeDynamicWindow

/-! # Reflection of the moving front when swapping the reference wall -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

def signedAngle (a b : ℝ) (e : Bool) := if e then a+b else a-b

lemma kernel_reverse (d a b : ℝ) (hd : 0 < d) (e : Bool) (v : ℝ) :
    kernel (d,signedAngle (d-a) (d-b) e) v = kernel (d,signedAngle a b e) v := by
  cases e
  · have he : B (d,signedAngle (d-a) (d-b) false) = -B (d,signedAngle a b false) := by
      simp only [B,signedAngle,Bool.false_eq_true,if_false]
      ring
    simp only [kernel,he,A,κ,angularFactor,sub_neg_eq_add,← sub_eq_add_neg]
    rw [add_comm (sin _ / _)]
  have he : B (d,signedAngle (d-a) (d-b) true) = 2*π - B (d,signedAngle a b true) := by
    simp only [B,signedAngle,if_true]
    field_simp
    ring
  have h₁ (x y : ℝ) : x + (2*π-y) = x-y+2*π := by ring
  have h₂ (x y : ℝ) : x - (2*π-y) = x+y-2*π := by ring
  simp only [kernel,he,A,κ,angularFactor,h₁,h₂,sin_add_two_pi,cos_add_two_pi,
    sin_sub_two_pi,cos_sub_two_pi]
  rw [add_comm (sin _ / _)]

theorem Gate.reverse (g : Gate) (d a b : ℝ) (hd : 0 < d) (e : Bool) (r s h p : ℝ) :
    g.moving (d,signedAngle (d-a) (d-b) e) r s h p =
      g.moving (d,signedAngle a b e) r s h p := by
  unfold Gate.moving
  have he : (fun v => sample ((d,signedAngle (d-a) (d-b) e),(r,s),v)) =
      (fun v => sample ((d,signedAngle a b e),(r,s),v)) := by
    funext v u
    rw [sample,sample,kernel_reverse _ _ _ hd]
  rw [he]


end Cone

end Polygon.Transfer.NormalForm
