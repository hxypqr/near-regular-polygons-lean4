import Polygon.OrbitTriangleShapeBase
import Polygon.TailArcArea
import Polygon.TailArcPerimeter
import Polygon.TailArcNormalsLift

/-! Exact side lengths, perimeter and area for the isosceles straight arc. -/

noncomputable section
namespace Polygon.Triangle.Shape
open OrbitMark OrbitFactor Real Tail Tail.Fan Filter Topology MeasureTheory

variable {R : Body}

lemma shear_point (s : ℝ) (i : Fin 3) :
    displaced (s • shear) i =
      !₂[(1+s) * vertex 3 i 0, (1-s) * vertex 3 i 1] := by
  rw [displaced, map_smul, shear_read]
  ext j
  fin_cases j <;> simp [diagonal] <;> ring

lemma chord0 (s : ℝ) :
    chord (s • shear) 0 = !₂[-√3*(1+s)/2, (1-s)/2] := by
  change displaced (s • shear) 1 - displaced (s • shear) 0 = _
  rw [shear_point, shear_point, v0, v1]
  ext j
  fin_cases j <;> simp <;> ring

lemma chord1 (s : ℝ) :
    chord (s • shear) 1 = !₂[0, -(1-s)] := by
  change displaced (s • shear) 2 - displaced (s • shear) 1 = _
  rw [shear_point, shear_point, v1, v2]
  ext j
  fin_cases j <;> simp
  ring

lemma chord2 (s : ℝ) :
    chord (s • shear) 2 = !₂[√3*(1+s)/2, (1-s)/2] := by
  change displaced (s • shear) 0 - displaced (s • shear) 2 = _
  rw [shear_point, shear_point, v0, v2]
  ext j
  fin_cases j <;> simp <;> ring

lemma side0 (s : ℝ) :
    dist (displaced (s • shear) 0) (displaced (s • shear) 1) = √(1+s+s^2) := by
  rw [dist_comm, dist_eq_norm]
  change ‖chord (s • shear) 0‖ = _
  rw [chord0, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  congr 1
  simp
  linear_combination ((1+s)^2 / 4) * sqrt3_sq

lemma side1 (s : ℝ) :
    dist (displaced (s • shear) 1) (displaced (s • shear) 2) = |1-s| := by
  rw [dist_comm, dist_eq_norm]
  change ‖chord (s • shear) 1‖ = _
  rw [chord1, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]
  exact abs_sub_comm _ _

lemma side2 (s : ℝ) :
    dist (displaced (s • shear) 2) (displaced (s • shear) 0) = √(1+s+s^2) := by
  rw [dist_comm, dist_eq_norm]
  change ‖chord (s • shear) 2‖ = _
  rw [chord2, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  congr 1
  simp
  linear_combination ((1+s)^2 / 4) * sqrt3_sq

lemma shear_tendsto : Tendsto (fun s : ℝ => s • shear) (𝓝 0) (𝓝 0) := by
  simpa using (show Continuous (fun s : ℝ => s • shear) by fun_prop).tendsto 0

theorem perimeter_shear (hR : Regular 3 R) :
    (Polygon.perimeter ∘ path (by decide) hR shear) =ᶠ[𝓝 (0:ℝ)]
      (fun s => 1-s+2*√(1+s+s^2)) := by
  filter_upwards [shear_tendsto.eventually (perimeter_sum (by decide) hR),
    gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)] with s hs hs'
  rw [Function.comp_apply, path, hs, Fin.sum_univ_three]
  rw [show (0:Fin 3)+1=1 by decide, show (1:Fin 3)+1=2 by decide,
    show (2:Fin 3)+1=0 by decide, side0, side1, side2, abs_of_pos (sub_pos.mpr hs')]
  ring

lemma jac_shear (s : ℝ) (i : Fin 3) :
    Physical.jac (s • shear) i = 1-s^2 := by
  have hp := (radial_pos (show 3 ≤ 3 from le_rfl) i).ne'
  have h00 : component i 0 0 shear = 1 := by
    simp [component, Tail.Fan.row, shear_read, diagonal]
    field_simp
    unfold Tail.Fan.radial
    ring
  have h10 : component i 1 0 shear = 0 := by
    simp [component, Tail.Fan.row, shear_read, diagonal, hp]
    ring
  have h11 : component i 1 1 shear = -1 := by
    simp [component, Tail.Fan.row, shear_read, diagonal]
    field_simp
    unfold Tail.Fan.radial
    ring
  simp only [Physical.jac, map_smul, smul_eq_mul, h00, h10, h11]
  ring

theorem area_shear (hR : Regular 3 R) :
    (Polygon.area ∘ path (by decide) hR shear) =ᶠ[𝓝 (0:ℝ)]
      (fun s => Polygon.area R * (1-s^2)) := by
  filter_upwards [shear_tendsto.eventually (area_fan (by decide) hR)] with s hs
  rw [Function.comp_apply, path, hs, reference_area (by decide) hR, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [jac_shear, mul_comm]

end Polygon.Triangle.Shape
