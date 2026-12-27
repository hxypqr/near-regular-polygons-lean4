import Polygon.OrbitMarkFixed
import Polygon.TailArcAreaCoeff
import Polygon.TailArcPerimeter
import Polygon.TailArcAngle
import Polygon.BridgeChord

/-! First heat coefficients on the dilation line of a regular marking.
All three formulas hold for general regular polygons. -/

noncomputable section
namespace Polygon.Triangle.Shape
open OrbitMark OrbitFactor Real Tail Tail.Fan Filter Topology MeasureTheory
variable {R : Body}

section RegularPolygon
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma read_dilation (hn : 3 ≤ n) (i : Fin n) :
    read i (dilation hn) = vertex n i := rfl

theorem area_dilation_coeff (hn : 3 ≤ n) (hR : Regular n R) :
    Wave.coeff (Polygon.area ∘ path hn hR (dilation hn)) 1 = 2 * Polygon.area R := by
  rw [area_coeff hn hR, if_neg one_ne_zero, if_pos rfl, areaLinear,
    reference_area hn hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := (radial_pos hn i).ne'
  have h00 : component i 0 0 (dilation hn) = 1 := by
    simp [component, Tail.Fan.row, read_dilation]
    field_simp
    unfold Tail.Fan.radial
    ring
  have h11 : component i 1 1 (dilation hn) = 1 := by
    simp [component, Tail.Fan.row, read_dilation]
    field_simp
    unfold Tail.Fan.radial
    ring
  rw [h00, h11, one_add_one_eq_two]

omit [NeZero n] in
lemma dilation_point (hn : 3 ≤ n) (s : ℝ) (i : Fin n) :
    displaced (s • dilation hn) i = (1+s) • vertex n i := by
  rw [displaced, map_smul, read_dilation, add_smul, one_smul]

theorem perimeter_dilation (hn : 3 ≤ n) (hR : Regular n R) :
    (Polygon.perimeter ∘ path hn hR (dilation hn)) =ᶠ[𝓝 (0:ℝ)]
      (fun s => (n:ℝ)*(1+s)) := by
  have ht : Tendsto (fun s : ℝ => s • dilation hn) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s • dilation hn) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (perimeter_sum hn hR),
    lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with s hs hs'
  have hp : 0 < 1+s := by linarith
  rw [Function.comp_apply, path, hs]
  simp [dilation_point, dist_smul₀, Real.norm_of_nonneg hp.le, Chord.side hn, mul_add]

private lemma first_coeff {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) :
    Wave.coeff f 1 = a := by
  rw [Wave.coeff, iteratedDerivWithin_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _
    (Set.left_mem_Icc.mpr zero_le_one))

theorem perimeter_dilation_coeff (hn : 3 ≤ n) (hR : Regular n R) :
    Wave.coeff (Polygon.perimeter ∘ path hn hR (dilation hn)) 1 = n := by
  apply first_coeff
  have hd : HasDerivAt (fun s : ℝ => (n:ℝ)*(1+s)) n 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul (n:ℝ)
  exact hd.congr_of_eventuallyEq (perimeter_dilation hn hR)

lemma tilt_dilation (hn : 3 ≤ n) (s : ℝ) (i : Fin n) :
    tilt (s • dilation hn) i = 0 := by
  have h : chord (s • dilation hn) i = (1+s) • chord (0:space n) i := by
    rw [chord, dilation_point, dilation_point, ← smul_sub, chord_zero]
  simp [tilt, h, (reference_chord hn i).1]

theorem angle_dilation (hn : 3 ≤ n) (s : ℝ) :
    angleCoeff (s • dilation hn) = angleCoeff (0:space n) := by
  simp [angleCoeff, Tail.Fan.delta, tilt_dilation, tilt_zero hn]

theorem angle_dilation_coeff (hn : 3 ≤ n) :
    Wave.coeff (fun s : ℝ => angleCoeff (s • dilation hn)) 1 = 0 := by
  apply first_coeff
  exact (hasDerivAt_const (0 : ℝ) (angleCoeff (0:space n))).congr_of_eventuallyEq
    (Eventually.of_forall (angle_dilation hn))

theorem angleMean_dilation (hn : 3 ≤ n) (s : ℝ) :
    angleMean (s • dilation hn) = angleMean (0:space n) := by
  have hθ : theta (s • dilation hn) = theta (0:space n) := by
    funext i
    rw [theta, theta_zero hn, tilt_dilation, add_zero]
  have hδ : Tail.Fan.delta (s • dilation hn) = Tail.Fan.delta (0:space n) := by
    funext i
    simp [Tail.Fan.delta, tilt_dilation, tilt_zero hn]
  unfold angleMean
  rw [hθ, hδ]

theorem angleMean_dilation_coeff (hn : 3 ≤ n) :
    Wave.coeff (fun s : ℝ => angleMean (s • dilation hn)) 1 = 0 := by
  apply first_coeff
  exact (hasDerivAt_const (0 : ℝ) (angleMean (0:space n))).congr_of_eventuallyEq
    (Eventually.of_forall (angleMean_dilation hn))

end RegularPolygon

def scale : space 3 := dilation (by decide)

lemma scale_read (i : Fin 3) : read i scale = vertex 3 i := rfl

theorem area_scale_coeff (hR : Regular 3 R) :
    Wave.coeff (Polygon.area ∘ path (by decide) hR scale) 1 = 2 * Polygon.area R :=
  area_dilation_coeff (by decide) hR

theorem perimeter_scale_coeff (hR : Regular 3 R) :
    Wave.coeff (Polygon.perimeter ∘ path (by decide) hR scale) 1 = 3 := by
  simpa only [scale, Nat.cast_ofNat] using perimeter_dilation_coeff (by decide) hR

theorem angle_scale_coeff :
    Wave.coeff (fun s : ℝ => angleCoeff (s • scale)) 1 = 0 :=
  angle_dilation_coeff (n := 3) (by decide)

theorem angleMean_scale_coeff :
    Wave.coeff (fun s : ℝ => angleMean (s • scale)) 1 = 0 :=
  angleMean_dilation_coeff (n := 3) (by decide)

end Polygon.Triangle.Shape
