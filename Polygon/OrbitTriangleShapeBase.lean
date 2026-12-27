import Polygon.OrbitMarkFixed
import Polygon.OrbitMetricGeneral

/-! The trace-free diagonal direction in the marked slice of the
equilateral triangle. Its dihedral orbit has vanishing average. -/

noncomputable section
namespace Polygon.Triangle.Shape
open OrbitMark Real
open scoped RealInnerProductSpace

lemma sqrt3_sq : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)

lemma radius_eq : OrbitMark.radius 3 = √3 / 3 := by
  norm_num [OrbitMark.radius, Real.sin_pi_div_three]
  field_simp
  nlinarith [sqrt3_sq]

lemma v0 : vertex 3 0 = !₂[√3 / 3, 0] := by
  rw [vertex_coords, radius_eq]
  simp [OrbitMark.angle]

lemma v1 : vertex 3 1 = !₂[-√3 / 6, 1/2] := by
  have h : OrbitMark.angle (1 : Fin 3) = π - π/3 := by
    norm_num [OrbitMark.angle]
    ring
  rw [vertex_coords, radius_eq, h, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  ext i
  fin_cases i <;> simp
  · ring
  · nlinarith [sqrt3_sq]

lemma v2 : vertex 3 2 = !₂[-√3 / 6, -(1/2)] := by
  have h : OrbitMark.angle (2 : Fin 3) = π/3 + π := by
    norm_num [OrbitMark.angle]
    ring
  rw [vertex_coords, radius_eq, h, Real.cos_add_pi, Real.sin_add_pi,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  ext i
  fin_cases i <;> simp
  · ring
  · nlinarith [sqrt3_sq]

def diagonal (x : Plane) : Plane := !₂[x 0, -x 1]

private lemma shear_mem : WithLp.toLp 2 (fun i => diagonal (vertex 3 i)) ∈ space 3 := by
  constructor
  · change (∑ i : Fin 3, diagonal (vertex 3 i)) = 0
    rw [Fin.sum_univ_three, v0, v1, v2]
    ext i
    fin_cases i <;> simp [diagonal]
    ring
  change (∑ i : Fin 3, ⟪J (vertex 3 i), diagonal (vertex 3 i)⟫) = 0
  rw [Fin.sum_univ_three, v0, v1, v2]
  simp [J, Selection.turn, diagonal, PiLp.inner_apply, Fin.sum_univ_two]
  ring

def shear : space 3 := ⟨WithLp.toLp 2 (fun i => diagonal (vertex 3 i)), shear_mem⟩

lemma shear_read (i : Fin 3) : read i shear = diagonal (vertex 3 i) := rfl

lemma shear_ne : shear ≠ 0 := by
  intro he
  have hx := shear_read 0
  rw [he, map_zero, v0] at hx
  have h := congrArg (fun z : Plane => z 0) hx
  simp [diagonal] at h
  exact (by positivity : 0 < √3 / 3).ne h

lemma shear_perp : ⟪shear, dilation (show 3 ≤ 3 from le_rfl)⟫ = 0 := by
  change ⟪shear.val, (dilation (show 3 ≤ 3 from le_rfl)).val⟫ = 0
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [dilation_entry, show ∀ i, shear.val i = diagonal (vertex 3 i) from fun _ => rfl,
    v0, v1, v2]
  simp [PiLp.inner_apply, Fin.sum_univ_two, diagonal, EuclideanSpace.real_norm_sq_eq]
  nlinarith [sqrt3_sq]

lemma avg_shear : OrbitMetric.avg (action 3) shear = 0 := by
  let d := dilation (show 3 ≤ 3 from le_rfl)
  have ho (g : DihedralGroup 3) : ⟪action 3 g shear, d⟫ = 0 := by
    have he : action 3 g d = d := dilation_fixed _ _
    have hs : ‖action 3 g (shear + d)‖ ^ 2 = ‖shear + d‖ ^ 2 :=
      congrArg (fun x : ℝ => x^2) (orthogonal 3 g (shear+d))
    rw [map_add, he, norm_add_sq_real, norm_add_sq_real, orthogonal 3 g shear] at hs
    have hz : ⟪shear, d⟫ = 0 := shear_perp
    linarith only [hs, hz]
  have ha : ⟪OrbitMetric.avg (action 3) shear, d⟫ = 0 := by
    rw [OrbitMetric.avg_apply, real_inner_smul_left, sum_inner]
    simp [ho]
  obtain ⟨t, ht⟩ := cyclic_fixed (show 3 ≤ 3 from le_rfl) (OrbitMetric.avg (action 3) shear)
    (fun a => OrbitMetric.avg_fixed (action 3) (DihedralGroup.r a) shear)
  rw [ht] at ha
  have ht' : t * ⟪d, d⟫ = 0 := (real_inner_smul_left d d t).symm.trans ha
  have hd : ⟪d, d⟫ ≠ 0 := inner_self_ne_zero.mpr (dilation_ne _)
  have hzero := (mul_eq_zero.mp ht').resolve_right hd
  subst t
  exact ht.trans (zero_smul ℝ d)

lemma sum_shear : (∑ g, action 3 g shear) = 0 := by
  have he := OrbitMetric.move_sum (action 3) shear
  simpa only [OrbitMetric.move_apply, avg_shear, sub_zero] using he

end Polygon.Triangle.Shape
