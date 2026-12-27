import Polygon.OrbitHexWaveCycle
import Polygon.OrbitHexWaveParametrix

/-! Stationary phase directly on the cyclic physical integral.
The leading term uses the radial factors of the original cone
propagators and the density on each sheet. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real MeasureTheory Transfer OrbitMark
open scoped SchwartzMap

variable {l T s : Arms} {p h : ℝ} {D : Circuit 6 3}

def Chart.integral (C : Chart l T s p) (a : V → ℂ) (h : ℝ) : ℂ :=
  ((↑(2*π*h):ℂ)^3)⁻¹ * ∫ x in C.g '' C.U, phase (cyclic l T s p x/h) * a x

theorem Chart.normal (C : Chart l T s p) (a : V → ℂ) (h : ℝ) :
    C.integral a h = phase ((p * ((∑ i, l i) - ∑ i, T i))/h) *
      oscillation (transport C.g C.U a) h := by
  rw [Chart.integral,C.change,oscillation,mul_left_comm]

theorem Chart.stationary (C : Chart l T s p) (a : V → ℂ)
    (A : 𝓢(E, ℂ)) (hA : pull A = transport C.g C.U a) (hh : 0 < h) :
    ‖C.integral a h - phase ((p * ((∑ i, l i) - ∑ i, T i))/h) *
      stationaryTerm h (transport C.g C.U a 0)‖ ≤
      √(2*π*h) * (h * major (fourierNormal A)) := by
  rw [C.normal,← mul_sub,norm_mul,norm_phase,one_mul,← hA]
  exact ((symbol_schwartz A).stationary hh).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (weight_le _) hh.le) (by positivity))

theorem Chart.sheet (C : Chart (lengths D 0) T s p) (hs : D.Cuts s) (hp : 0 < p)
    (hT : (∑ i, T i) = totalLength D.legs 0) (η : Fin 3 → Bool)
    (a : V → ℂ) (ha : a 0 = ↑(unscaled D s η))
    (A : 𝓢(E, ℂ)) (hA : pull A = transport C.g C.U a) (hh : 0 < h) :
    ‖C.integral a h - stationaryTerm h (↑(D.principal s η p))‖ ≤
      √(2*π*h) * (h * major (fourierNormal A)) := by
  have ht : (∑ i, lengths D 0 i) = ∑ i, T i := hT.symm
  have he := C.stationary a A hA hh
  rw [ht,sub_self,mul_zero,zero_div,show phase 0 = 1 by simp [phase],one_mul,
    C.principal hs hp η ha] at he
  exact he

theorem Chart.sheets (C : Chart (lengths D 0) T s p) (hs : D.Cuts s) (hp : 0 < p)
    (b : Cutoff) (a : (Fin 3 → Bool) → V → ℂ)
    (ha : ∀ η, a η 0 = ↑(unscaled D s η)) :
    b.chi 3 p • (∑ η, transport C.g C.U (a η) 0) = (↑(D.W * b.band.weight p):ℂ) := by
  simp only [fun η => C.principal hs hp η (ha η)]
  rw [← Complex.ofReal_sum,Complex.real_smul,← Complex.ofReal_mul,
    D.principal_eq hs b]

end Polygon.Hexagon.Packet.Quadratic
