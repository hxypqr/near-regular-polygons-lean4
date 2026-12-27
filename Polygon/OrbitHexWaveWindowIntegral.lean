import Polygon.OrbitHexWaveWindowBound

/-! Integration over frequency and basepoint without any loss in the
uniform order of the stationary phase error. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory Transfer OrbitMark Quadratic
open scoped SchwartzMap

def average (L : ℝ) (F : ℝ → ℝ → ℂ) := ∫ t in Set.Icc 0 L, ∫ p, F t p

def Admissible (L : ℝ) (F : ℝ → ℝ → ℂ) : Prop :=
  IntegrableOn (fun t => ∫ p, F t p) (Set.Icc 0 L) ∧
    ∀ t ∈ Set.Icc 0 L, Integrable (F t)

lemma chi_integrable (C : Cutoff) : Integrable (C.chi 3) := by
  have hr : Continuous (fun t : ℝ => t ^ ((↑(3:ℕ):ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  exact (C.band.continuous.mul hr).integrable_of_hasCompactSupport C.band.compact.mul_right

variable {D : Circuit 6 3} {C : Cutoff} {L h M : ℝ} {y : space 6} {F : ℝ → ℝ → ℂ}

lemma leadingDensity_eq (D : Circuit 6 3) (C : Cutoff) (h v p : ℝ) :
    leadingDensity D C h v p =
      stationaryTerm h (D.W • C.band.weight p • phase (p*v)) := by
  simp only [leadingDensity,stationaryTerm,Complex.real_smul,Complex.ofReal_mul]
  ring

lemma leadingDensity_integrable (D : Circuit 6 3) (C : Cutoff) (h v : ℝ) :
    Integrable (leadingDensity D C h v) := by
  have he : leadingDensity D C h v = fun p =>
      √(2*π*h) • (phase (3*π/4) * (D.W • C.band.weight p • phase (p*v))) :=
    funext (leadingDensity_eq D C h v)
  rw [he]
  exact (((profile_integrable C v).smul D.W).const_mul (phase (3*π/4))).smul (√(2*π*h))

lemma leadingDensity_value (D : Circuit 6 3) (C : Cutoff) (h v : ℝ) :
    (∫ p, leadingDensity D C h v p) = stationaryTerm h (D.W • profile C v) := by
  simp_rw [leadingDensity_eq]
  simp only [stationaryTerm,profile,integral_smul,integral_const_mul]

theorem average_error (hL : 0 < L) (hh : 0 < h) (ha : Admissible L F)
    (he : ∀ t ∈ Set.Icc 0 L, ∀ p,
      ‖F t p - leadingDensity D C h (flightShift D L h y) p‖ ≤ |C.chi 3 p| * M) :
    ‖average L F - main C L D h y‖ ≤ L * ((∫ p, |C.chi 3 p|) * M) := by
  let v := flightShift D L h y
  let b := ∫ p, leadingDensity D C h v p
  have hb : (∫ _ in Set.Icc 0 L, b) = main C L D h y := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,
      ← stationary_center C D L hh]
    unfold b
    rw [leadingDensity_value]
    change L • stationaryTerm h (D.W • profile C v) = stationaryTerm h (L • D.W • profile C v)
    simp only [stationaryTerm,Complex.real_smul]
    ring
  rw [average,← hb,← integral_sub ha.1 (integrableOn_const measure_Icc_lt_top.ne)]
  have hg : Integrable (fun p => |C.chi 3 p| * M) := (chi_integrable C).abs.mul_const M
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Set.Icc 0 L) (C:=∫ p, |C.chi 3 p| * M)
      measure_Icc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold b
    rw [← integral_sub (ha.2 _ ht) (leadingDensity_integrable _ _ _ _)]
    exact norm_integral_le_of_norm_le hg (ae_of_all _ (he t ht))
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul,
      integral_mul_const]

end Polygon.Hexagon.Packet
