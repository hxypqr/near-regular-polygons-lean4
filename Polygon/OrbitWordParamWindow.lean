import Polygon.OrbitWordParamCycle
import Polygon.OrbitWordParamSchwartz

/-! # Physical oscillatory integrals and their stationary terms -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n : ℕ} [NeZero n]

open scoped SchwartzMap

variable {l T s : Arms m} {p h : ℝ} {D : Circuit n (m+1)}

def Chart.integral (C : Chart l T s p) (a : V m → ℂ) (h : ℝ) : ℂ :=
  ((↑(2*π*h):ℂ)^(m+1))⁻¹ * ∫ x in C.g '' C.U, phase (cyclic l T s p x/h) * a x

theorem Chart.normal (C : Chart l T s p) (a : V m → ℂ) (h : ℝ) :
    C.integral a h = phase ((p * ((∑ i, l i) - ∑ i, T i))/h) *
      oscillation (transport C.g C.U a) h := by
  rw [Chart.integral,C.change,oscillation,mul_left_comm]

theorem Chart.stationary (C : Chart l T s p) (a : V m → ℂ)
    (A : 𝓢(E m, ℂ)) (hA : pull A = transport C.g C.U a) (hh : 0 < h) :
    ‖C.integral a h - phase ((p * ((∑ i, l i) - ∑ i, T i))/h) *
      stationaryTerm m h (transport C.g C.U a 0)‖ ≤
      amplitude m h * (h * major (fourierNormal A)) := by
  rw [C.normal,← mul_sub,norm_mul,norm_phase,one_mul,← hA]
  exact ((symbol_schwartz A).stationary hh).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (weight_le _) hh.le) (amplitude_pos m hh).le)

theorem Chart.sheet (C : Chart (lengths D 0) T s p) (hs : D.Cuts s) (hp : 0 < p)
    (hT : (∑ i, T i) = totalLength D.legs 0) (η : Fin (m+1) → Bool)
    (a : V m → ℂ) (ha : a 0 = ↑(unscaled D s η))
    (A : 𝓢(E m, ℂ)) (hA : pull A = transport C.g C.U a) (hh : 0 < h) :
    ‖C.integral a h - stationaryTerm m h (↑(D.principal s η p))‖ ≤
      amplitude m h * (h * major (fourierNormal A)) := by
  have ht : (∑ i, lengths D 0 i) = ∑ i, T i := hT.symm
  have he := C.stationary a A hA hh
  rw [ht,sub_self,mul_zero,zero_div,show phase 0 = 1 by simp [phase],one_mul,
    C.principal hs hp η ha] at he
  exact he

theorem Chart.sheets (C : Chart (lengths D 0) T s p) (hs : D.Cuts s) (hp : 0 < p)
    (b : Cutoff) (a : (Fin (m+1) → Bool) → V m → ℂ)
    (ha : ∀ η, a η 0 = ↑(unscaled D s η)) :
    b.chi (m+1) p • (∑ η, transport C.g C.U (a η) 0) = (↑(D.W * b.band.weight p):ℂ) := by
  simp only [fun η => C.principal hs hp η (ha η)]
  rw [← Complex.ofReal_sum,Complex.real_smul,← Complex.ofReal_mul,
    D.principal_eq hs b]
end Polygon.Transfer.NormalForm
