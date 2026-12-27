import Polygon.OrbitHexWaveRidge
import Polygon.OrbitHexWaveRadial

/-! Pointwise frequency amplitudes imply both angular operator estimates.
No bound on the derivative in an angular direction is needed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory

variable {h a C : ℝ} {K : Point → Point → ℂ}

def cauchy (hc : π ≤ C) : Profile C where
  f x := (1 + x^2)⁻¹
  small x := ⟨by positivity,inv_le_one_of_one_le₀ (by simpa using sq_nonneg x)⟩
  integ := integrable_inv_one_add_sq
  mass := integral_univ_inv_one_add_sq.le.trans hc

structure Radial (K : Point → Point → ℂ) (h a C : ℝ) where
  time : ℝ
  outgoing : Strip C a
  incoming : Strip C a
  measurable : StronglyMeasurable (Function.uncurry K)
  frequency : Point → Point → ℝ → ℂ
  support : ∀ x y, Amplitude (frequency x y)
  zero : ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖frequency x y t‖ ≤ (C * outgoing.weight x * incoming.weight y) / 2
  second : ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖deriv (deriv (frequency x y)) t‖ ≤ (C * outgoing.weight x * incoming.weight y) / 2
  formula : ∀ x y, K x y = pulse (frequency x y) ((x.1 + y.1 - time)/h) / (h:ℂ)

def Radial.ridge (H : Radial K h a C) (hh : 0 < h) (hc : π ≤ C) :
    Ridge K h a C where
  time := H.time
  outgoing := H.outgoing
  incoming := H.incoming
  measurable := H.measurable
  decay := cauchy hc
  physical x y := by
    rw [H.formula,norm_div,Complex.norm_real,Real.norm_of_nonneg hh.le]
    refine (div_le_div_of_nonneg_right
      (pulse_decay (H.support x y) _ (H.zero x y) (H.second x y)) hh.le).trans
        (le_of_eq ?_)
    simp only [cauchy]
    ring

end Polygon.Hexagon.Packet.Strict
