import Polygon.OrbitSquareCoordPhysical
import Polygon.TailArcArea
import Polygon.OrbitSquareDomainArea

/-! # Area of the marked square is the affine determinant -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Real MeasureTheory Filter Topology Tail.Fan
open Tail.Physical (cell jac)

lemma cell_measure (i : Fin 4) :
    volume.real (cell i) = volume.real (cell (0:Fin 4)) := by
  have he : shift i '' cell (0:Fin 4) = cell i := by
    change (shift i).toLinearEquiv.toLinearMap '' _ = _
    rw [cell,LinearMap.image_convexHull]
    simp [cell,Set.image_insert_eq,Set.image_singleton,shift_vertex]
  have hm : MeasurableSet (cell i) :=
    ((show ({0,vertex 4 i,vertex 4 (i+1)} : Set Plane).Finite by simp).isCompact_convexHull ℝ).measurableSet
  have h := (shift i).measurePreserving.measure_preimage hm.nullMeasurableSet
  rw [← he,Set.preimage_image_eq _ (shift i).injective,he] at h
  exact congrArg ENNReal.toReal h.symm

lemma jac_wedge (x : Slice) (i : Fin 4) :
    Selection.wedge (displaced x i) (displaced x (i+1)) = jac x i * (1/2) := by
  have hg (y z : Plane) :
      Selection.wedge (forward x i y) (forward x i z) = jac x i * Selection.wedge y z := by
    simp [Selection.wedge,forward,jac]
    ring
  have hr : radial i = 1/2 := by
    have he : OrbitMark.angle (1:Fin 4) = π/2 := by norm_num [OrbitMark.angle]; ring
    rw [radial_formula,he,sin_pi_div_two,mul_one]
    have hc := c_sq
    unfold c at hc
    nlinarith
  rw [displaced,displaced,← left_ray (by decide),← right_ray (by decide),hg]
  exact congrArg (jac x i * ·) hr

set_option maxHeartbeats 800000 in
lemma total_wedge (x : Slice) :
    ∑ i, Selection.wedge (displaced x i) (displaced x (i+1)) = 2 * det x := by
  rw [Fin.sum_univ_four,← determinant]
  rw [show (0:Fin 4)+1=1 by decide,show (1:Fin 4)+1=2 by decide,
    show (2:Fin 4)+1=3 by decide,show (3:Fin 4)+1=0 by decide]
  simp only [transform]
  simp [Selection.wedge,signs]
  ring

variable {R : Body}

theorem area_marked (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0 : Slice), area (body hn hR x) = det x := by
  have hc := Tail.reference_area hn hR
  rw [Square.Domain.area_eq_one hR] at hc
  have hc' : volume.real (cell (0:Fin 4)) = 1/4 := by
    simp only [cell_measure,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
    norm_num at hc
    linarith
  filter_upwards [Tail.area_fan hn hR] with x hx
  have h := total_wedge x
  simp only [jac_wedge,← Finset.sum_mul] at h
  simp only [hx,cell_measure,hc',← Finset.sum_mul]
  linarith

end OrbitFactor.Quad.Physical
end Polygon
