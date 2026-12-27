import Polygon.CapacityBesselMatches
import Polygon.CapacitySectorPatch

/-! Normalizing the coefficients of the regular Bessel series directly
from the continuous Dirichlet trace on the reference arc. -/

noncomputable section
namespace Polygon.Capacity
open Real Set Dirichlet
open scoped NNReal

structure BesselTrace where
  ν : ℝ
  τ : ℝ
  low : 1 ≤ ν
  high : ν ≤ 4
  nonneg : 0 ≤ τ
  small : τ ≤ 1
  trace : ℝ → ℝ
  continuous : Continuous trace

namespace BesselTrace

variable (T : BesselTrace)

def coefficient : ℕ → ℝ
  | 0 => 0
  | n+1 => Arc.coeff T.trace n / Bessel.F (((n:ℝ)+1)*T.ν) T.τ

def expansion : Expansion :=
  ⟨T.ν,T.τ,T.low,T.high,T.nonneg,T.small,T.coefficient⟩

lemma arc_coeff : T.expansion.arcCoeff = Arc.coeff T.trace := by
  funext n
  have h : 0 < Bessel.F (((n:ℝ)+1)*T.ν) T.τ :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/3) (T.expansion.arc_factor n).1
  change T.coefficient (n+1) * Bessel.F (((n:ℝ)+1)*T.ν) T.τ = _
  rw [coefficient,div_mul_cancel₀ _ h.ne']

theorem arc_matches : Arc.Matches T.expansion.arcCoeff T.trace := by
  rw [T.arc_coeff]
  exact Arc.matches_coeff T.continuous

theorem bounded {L : ℝ≥0} (h : ∀ t ∈ Icc 0 π, |T.trace t| ≤ L*π) :
    BoundedSeries T.expansion L :=
  ⟨rfl,T.trace,T.arc_matches,h⟩

theorem ground {L : ℝ≥0} {δ : ℝ} (h : Arc.PositiveArc T.trace δ L) :
    GroundSeries T.expansion δ L :=
  ⟨rfl,T.trace,T.arc_matches,h⟩

lemma coefficient_bound {M : ℝ} (h : ∀ t ∈ Icc 0 π, |T.trace t| ≤ M) (n : ℕ) :
    |T.expansion.coeff n| ≤ 3*M := by
  cases n with
  | zero =>
    have hm := (abs_nonneg _).trans (h 0 (left_mem_Icc.mpr pi_pos.le))
    change |(0:ℝ)| ≤ _
    rw [abs_zero]; positivity
  | succ n => exact T.expansion.coefficients T.arc_matches h n

end BesselTrace
end Polygon.Capacity
