import Polygon.OrbitHexWaveSchwartz
import Polygon.OrbitHexWaveOrigin

/-! Combining the normal stationary estimate with the principal symbol
on the two-dimensional critical manifold. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory Transfer OrbitMark Quadratic
open scoped SchwartzMap

def stationaryTerm (h : ℝ) (z : ℂ) := √(2*π*h) • (phase (3*π/4) * z)

lemma stationary_center (C : Cutoff) (D : Circuit 6 3) (L : ℝ) {h : ℝ} (_hh : 0 < h)
    (y : space 6) : stationaryTerm h (center C D L h y) = main C L D h y := by
  rw [stationaryTerm,center,main,prefactor,show (3:ℝ)/2-1 = 1/2 by norm_num,
    Real.sqrt_mul (by positivity),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

def CompactFamily (a : ℝ → ℝ → 𝓢(Quadratic.E, ℂ)) : Prop :=
  ∃ K : Set 𝓢(Quadratic.E, ℂ), IsCompact K ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, a h s ∈ K

variable {C : Cutoff} {D : Circuit 6 3} {L : ℝ} {x : space 6}
    {a : ℝ → ℝ → 𝓢(Quadratic.E, ℂ)}

theorem CompactFamily.error (H : CompactFamily a) :
    Rate (3/2) (fun h s => oscillation (pull (a h s)) h - stationaryTerm h (a h s 0)) := by
  obtain ⟨K,hK,ha⟩ := H
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (major_continuous.comp continuous_fourierNormal).continuousOn
  refine ⟨√(2*π)*B,?_⟩
  filter_upwards [ha,self_mem_nhdsWithin] with h he hh s hs
  change 0 < h at hh
  have hu : Quadratic.weight (pull (fourierNormal (a h s))) ≤ B := by
    exact (weight_le _).trans ((le_abs_self _).trans (hB _ (he s hs)))
  refine ((symbol_schwartz (a h s)).stationary hh).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hh.le) (by positivity)).trans ?_)
  rw [Real.sqrt_mul (by positivity),sqrt_eq_rpow h,
    show (3:ℝ)/2 = 1/2+1 by norm_num,Real.rpow_add hh,Real.rpow_one]
  exact le_of_eq (by ring)

theorem Origin.stationary (T : Origin C D L x (fun h s => a h s 0)) (hL : 0 < L) :
    Rate 1 (fun h s => stationaryTerm h (a h s 0) - main C L D h (s • x)) := by
  obtain ⟨B,hB⟩ := T.estimate hL
  refine ⟨√(2*π)*B,?_⟩
  filter_upwards [hB,self_mem_nhdsWithin] with h hb hh s hs
  change 0 < h at hh
  rw [← stationary_center C D L hh,stationaryTerm,stationaryTerm,← smul_sub,
    ← mul_sub,norm_smul,norm_mul,norm_phase,one_mul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hb s hs) (by positivity)).trans ?_
  rw [Real.sqrt_mul (by positivity),← Real.sqrt_eq_rpow,Real.rpow_one]
  have he := Real.sq_sqrt hh.le
  exact le_of_eq (by linear_combination (√(2*π)*B) * he)

theorem CompactFamily.patch (H : CompactFamily a)
    (T : Origin C D L x (fun h s => a h s 0)) (hL : 0 < L) :
    Rate 1 (fun h s => oscillation (pull (a h s)) h - main C L D h (s • x)) := by
  simpa only [sub_add_sub_cancel] using
    ((H.error.lower (show (1:ℝ) ≤ 3/2 by norm_num)).add (T.stationary hL))

end Polygon.Hexagon.Packet
