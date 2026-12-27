import Polygon.OrbitHexWaveWeight

/-! Smooth 1-Lipschitz approximations to the distance from the
complement of a ball. The approximation is supported on that ball. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

def radial (c : Plane) (ε : ℝ) (x : Plane) := √(ε^2 + ‖x-c‖^2)

variable {R ε : ℝ}

lemma radial_smooth (c : Plane) (hε : 0 < ε) : ContDiff ℝ ∞ (radial c ε) :=
  (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt
    (fun _ => by positivity)

lemma radial_le (c : Plane) (x : Plane) (hε : 0 < ε) :
    radial c ε x ≤ ε + dist x c := by
  rw [dist_eq_norm,radial,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [norm_nonneg (x-c)]⟩

lemma le_radial (c : Plane) (x : Plane) (ε : ℝ) : dist x c ≤ radial c ε x := by
  rw [dist_eq_norm,radial]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma radial_deriv (c : Plane) (ε : ℝ) (x : Plane) :
    ‖fderiv ℝ (radial c ε) x‖ ≤ 1 := by
  have he (y z : Plane) : radial c ε y ≤ radial c ε z + dist y z := by
    have hu := le_radial c z ε
    rw [dist_eq_norm] at hu
    have ht := dist_triangle y z c
    rw [dist_eq_norm y c,dist_eq_norm z c] at ht
    rw [radial,Real.sqrt_le_iff]
    refine ⟨add_nonneg ((norm_nonneg _).trans hu) dist_nonneg,?_⟩
    have hs : radial c ε z ^ 2 = ε^2+‖z-c‖^2 := sq_sqrt (by positivity)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      mul_le_mul_of_nonneg_right hu (dist_nonneg (x:=y) (y:=z))]
  have hl : LipschitzWith 1 (radial c ε) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    have hx := he z y
    rw [dist_comm] at hx
    constructor <;> linarith [he y z]
  exact norm_fderiv_le_of_lipschitz ℝ hl

def primitive (b : ContDiffBump (0:ℝ)) (s : ℝ) := ∫ u in s..b.rOut, b u

lemma primitive_deriv (b : ContDiffBump (0:ℝ)) (s : ℝ) :
    HasDerivAt (primitive b) (-b s) s :=
  intervalIntegral.integral_hasDerivAt_left (b.continuous.intervalIntegrable _ _)
    (b.continuous.stronglyMeasurableAtFilter _ _) b.continuous.continuousAt

lemma primitive_smooth (b : ContDiffBump (0:ℝ)) : ContDiff ℝ ∞ (primitive b) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (primitive_deriv b s).differentiableAt,?_⟩
  have he : deriv (primitive b) = -⇑b := funext fun s => (primitive_deriv b s).deriv
  rw [he]
  exact b.contDiff.neg

lemma primitive_zero (b : ContDiffBump (0:ℝ)) {s : ℝ} (hs : b.rOut ≤ s) :
    primitive b s = 0 := by
  rw [primitive,intervalIntegral.integral_symm]
  have he : (∫ u in b.rOut..s, b u) = ∫ _ in b.rOut..s, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro u hu
    exact b.zero_of_le_dist (hu.1.trans (by rw [dist_zero_right,Real.norm_eq_abs];exact le_abs_self _))
  rw [he]
  simp

lemma primitive_lower (b : ContDiffBump (0:ℝ)) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ b.rIn) :
    b.rIn-s ≤ primitive b s := by
  have he : (∫ u in s..b.rIn, b u) = ∫ _ in s..b.rIn, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro u ht
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg (hs.trans ht.1)]
    exact ht.2
  rw [primitive,← intervalIntegral.integral_add_adjacent_intervals
    (b.continuous.intervalIntegrable s b.rIn) (b.continuous.intervalIntegrable _ _),
    he,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg b.rIn_lt_rOut.le
    (fun _ _ => b.nonneg))

end Polygon.Hexagon.Packet.Energy
