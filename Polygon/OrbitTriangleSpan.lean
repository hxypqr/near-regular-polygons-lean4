import Polygon.OrbitTriangleConnection
import Polygon.OrbitTriangleDimension
import Polygon.OrbitTriangleMatrix
import Polygon.OrbitTriangleRadial
import Polygon.OrbitTriangleShapeCorner
import Polygon.Regular

/-! # Geometric rank of the triangle in the actual invariant coordinates -/
noncomputable section
namespace Polygon.OrbitFactor.Low
open Filter Topology Module OrbitMark OrbitMetric CornerRate Real
open Polygon.Triangle.Shape
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {ι : Type} [Fintype ι] {R : Body}

set_option maxHeartbeats 1700000 in
theorem triangle_from_corner (hR : Regular 3 R) (hc : ClassicalPolygon)
    (A : Invariants 3 ι)
    (hs : Wave.coeff (fun s : ℝ => Tail.Fan.angleCoeff (s • shear)) 2 = 81/(16*π^2) ∧
      Wave.coeff (fun s : ℝ => Tail.Fan.angleCoeff (s • shear)) 3 =
        81/(16*π^2)*(3*√3/(2*π)-1)) :
    TriangleInput realLaw (by decide) hR A (11/20) (Tail.arcBound (by decide) hR) := by
  have hn : 3 ≤ 3 := le_rfl
  obtain ⟨D,hD,T,hT⟩ := geometry_tests hn hR hc A
  refine ⟨A.triangle_dimension,D,hD,T,?_⟩
  rw [hT]
  obtain ⟨P,d,hz,hd,hP⟩ := coords_expansion A.generates.1 A.degrees
  have hL {k : ℕ} := evaluate_row (k:=k) A D hD hz hd hP (Tail.Fan.perimeter_analytic hn hR)
    (fun g => Eventually.of_forall (Tail.Fan.perimeter_invariant hn hR g))
  have hA {k : ℕ} := evaluate_row (k:=k) A D hD hz hd hP (area_analytic hn hR)
    (fun g => Eventually.of_forall (Tail.Fan.area_invariant hn hR g))
  have hC {k : ℕ} := evaluate_row (k:=k) A D hD hz hd hP (Tail.Fan.angle_analytic hn)
    (Tail.Fan.angleCoeff_invariant hn hR hc)
  refine triangle_span_test A.triangle_dimension (u := P 1 (fun _ => scale))
    (v := P 2 (fun _ => shear)) (w := P 3 (fun _ => shear))
    (area_pos R) (by positivity : 0 < 81/(16*π^2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hL scale (k:=1) (by decide) (by decide) (.inl rfl)).trans (perimeter_scale_coeff hR)
  · exact (hA scale (k:=1) (by decide) (by decide) (.inl rfl)).trans (area_scale_coeff hR)
  · exact (hC scale (k:=1) (by decide) (by decide) (.inl rfl)).trans angle_scale_coeff
  · exact (hL shear (k:=2) (by decide) (by decide) (.inr sum_shear)).trans (perimeter_coeff23 hR).1
  · exact (hA shear (k:=2) (by decide) (by decide) (.inr sum_shear)).trans (area_coeff23 hR).1
  · exact (hC shear (k:=2) (by decide) (by decide) (.inr sum_shear)).trans hs.1
  · exact (hL shear (k:=3) (by decide) (by decide) (.inr sum_shear)).trans
      ((perimeter_coeff23 hR).2.trans (by norm_num))
  · exact (hA shear (k:=3) (by decide) (by decide) (.inr sum_shear)).trans (area_coeff23 hR).2
  · exact (hC shear (k:=3) (by decide) (by decide) (.inr sum_shear)).trans hs.2

theorem triangle_inputs (hR : Regular 3 R) (hc : ClassicalPolygon)
    (A : Invariants 3 ι) :
    TriangleInput realLaw (by decide) hR A (11/20) (Tail.arcBound (by decide) hR) :=
  triangle_from_corner hR hc A angle_coeff23

end Polygon.OrbitFactor.Low
