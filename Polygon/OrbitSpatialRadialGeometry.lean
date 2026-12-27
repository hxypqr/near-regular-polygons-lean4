import Polygon.OrbitSpatialRadialLegs
import Polygon.OrbitSpatialRadialPair

/-! # The radial derivative at a tip implies transversality of the logarithmic phase -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open OrbitMark Shear.Billiard Angular CornerRate.Sector.Radial

lemma speed_flat (c y b : Plane) :
    speed (flatLeg c y b) 0 = inner ℝ (unitDir (y-b)) (y-c) := by
  rw [speed,distance_flat,show point c y 0 = y by simp [point],exp_zero]
  simp only [flatLeg,unitDir,real_inner_smul_left,dist_eq_norm,one_pow,mul_one]
  have he : inner ℝ (y-b) (y-c) = ‖y-c‖^2 + inner ℝ (y-c) (c-b) := by
    calc
      _ = inner ℝ ((y-c)+(c-b)) (y-c) := by rw [sub_add_sub_cancel]
      _ = _ := by rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (c-b)]
  rw [he,div_eq_inv_mul]

lemma cone_positive {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < squareAt (coneLeg r s 1) 0 := by
  simp only [squareAt,coneLeg,exp_zero]
  positivity

theorem cone_flat {c y b : Plane} {s : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : y ≠ b)
    (hv : 0 < deriv (fun u : ℝ => Shear.Billiard.broken c b (y + u • unitDir (y-c))) 0) :
    Transverse (coneLeg (dist y c) s 1,flatLeg c y b,1,1) 0 := by
  have hp := dist_pos.mpr hr
  have hf : 0 < squareAt (flatLeg c y b) 0 := by
    rw [square_flat,show point c y 0 = y by simp [point]]
    exact pow_pos (dist_pos.mpr hb) _
  refine ⟨cone_positive hp hs,hf,one_ne_zero,one_ne_zero,?_⟩
  have hu := Angular.unit_norm (sub_ne_zero.mpr hr)
  have hd : deriv (fun u : ℝ => Shear.Billiard.broken c b (y + u • unitDir (y-c))) 0 =
      inner ℝ (unitDir (y-c)) (unitDir (y-c)) + inner ℝ (unitDir (y-b)) (unitDir (y-c)) :=
    ((dist_first hr _).add (dist_first hb _)).deriv
  rw [hd,real_inner_self_eq_norm_sq,hu] at hv
  simp only [p,q,one_mul,speed_cone hp hs,speed_flat]
  have he : inner ℝ (unitDir (y-b)) (y-c) =
      dist y c * inner ℝ (unitDir (y-b)) (unitDir (y-c)) := by
    rw [show unitDir (y-c) = ‖y-c‖⁻¹ • (y-c) from rfl,real_inner_smul_right,← dist_eq_norm,
      mul_inv_cancel_left₀ hp.ne']
  rw [he]
  exact ne_of_gt (by nlinarith [mul_pos hp hv])

end Polygon.Transfer.NormalForm.Sectors.Radial
