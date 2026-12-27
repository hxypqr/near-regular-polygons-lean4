import Polygon.OrbitWordParamWindowBound
import Polygon.OrbitHexWaveLocal

/-! # Integrating the basepoint and free frequency, with a uniform error -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n : ℕ} [NeZero n]

open scoped SchwartzMap

def average (L : ℝ) (F : ℝ → ℝ → ℂ) := ∫ t in Set.Icc 0 L, ∫ p, F t p

def Admissible (L : ℝ) (F : ℝ → ℝ → ℂ) : Prop :=
  IntegrableOn (fun t => ∫ p, F t p) (Set.Icc 0 L) ∧
    ∀ t ∈ Set.Icc 0 L, Integrable (F t)

lemma chi_integrable (m : ℕ) (C : Cutoff) : Integrable (C.chi (m+1)) := by
  have hr : Continuous (fun t : ℝ => t ^ ((↑(m+1:ℕ):ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  exact (C.band.continuous.mul hr).integrable_of_hasCompactSupport C.band.compact.mul_right

variable {D : Circuit n (m+1)} {C : Cutoff} {L h M : ℝ} {y : space n} {F : ℝ → ℝ → ℂ}

lemma leadingDensity_eq (D : Circuit n (m+1)) (C : Cutoff) (h v p : ℝ) :
    leadingDensity D C h v p =
      stationaryTerm m h (D.W • C.band.weight p • phase (p*v)) := by
  simp only [leadingDensity,stationaryTerm,Complex.real_smul,Complex.ofReal_mul]
  ring

lemma leadingDensity_integrable (D : Circuit n (m+1)) (C : Cutoff) (h v : ℝ) :
    Integrable (leadingDensity D C h v) := by
  have he : leadingDensity D C h v = fun p =>
      amplitude m h • (phase (((m:ℝ)+1)*π/4) * (D.W • C.band.weight p • phase (p*v))) :=
    funext (leadingDensity_eq D C h v)
  rw [he]
  exact (((profile_integrable C v).smul D.W).const_mul (phase (((m:ℝ)+1)*π/4))).smul (amplitude m h)

lemma leadingDensity_value (D : Circuit n (m+1)) (C : Cutoff) (h v : ℝ) :
    (∫ p, leadingDensity D C h v p) = stationaryTerm m h (D.W • profile C v) := by
  simp_rw [leadingDensity_eq]
  simp only [stationaryTerm,profile,integral_smul,integral_const_mul]

def contribution (C : Cutoff) (L : ℝ) (D : Circuit n (m+1)) (h : ℝ) (y : space n) : ℂ :=
  L • stationaryTerm m h (D.W • profile C (flightShift D L h y))

theorem average_error (hL : 0 < L) (ha : Admissible L F)
    (he : ∀ t ∈ Set.Icc 0 L, ∀ p,
      ‖F t p - leadingDensity D C h (flightShift D L h y) p‖ ≤ |C.chi (m+1) p| * M) :
    ‖average L F - contribution C L D h y‖ ≤ L * ((∫ p, |C.chi (m+1) p|) * M) := by
  let v := flightShift D L h y
  let b := ∫ p, leadingDensity D C h v p
  have hb : (∫ _ in Set.Icc 0 L, b) = contribution C L D h y := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero]
    unfold b
    rw [leadingDensity_value]
    rfl
  rw [average,← hb,← integral_sub ha.1 (integrableOn_const measure_Icc_lt_top.ne)]
  have hg : Integrable (fun p => |C.chi (m+1) p| * M) := (chi_integrable m C).abs.mul_const M
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Set.Icc 0 L) (C:=∫ p, |C.chi (m+1) p| * M)
      measure_Icc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold b
    rw [← integral_sub (ha.2 _ ht) (leadingDensity_integrable _ _ _ _)]
    exact norm_integral_le_of_norm_le hg (ae_of_all _ (he t ht))
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul,
      integral_mul_const]
end Polygon.Transfer.NormalForm
