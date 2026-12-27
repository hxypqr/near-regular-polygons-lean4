import Polygon.OrbitHexWaveWindow

/-! A single physical window before integrating either free variable.
Only transport of a compact family of symbols, and the value of the
symbol at the critical point, enter the pointwise hypotheses. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory Transfer OrbitMark Quadratic
open scoped SchwartzMap

def leadingDensity (D : Circuit 6 3) (C : Cutoff) (h v p : ℝ) : ℂ :=
  phase (p*v) * stationaryTerm h (↑(D.W * C.band.weight p))

def flightShift (D : Circuit 6 3) (L h : ℝ) (y : space 6) :=
  (totalLength D.legs (h • y) - L) / h

structure Window (D : Circuit 6 3) (C : Cutoff) (L h p : ℝ) (y : space 6)
    (K : Set 𝓢(Quadratic.E, ℂ)) (M : ℝ) (z : ℂ) where
  T : Arms
  elapsed : ∑ i, T i = L
  s : Arms
  chart : Quadratic.Chart (lengths D (h • y)) T s p
  a : V → ℂ
  A : 𝓢(Quadratic.E, ℂ)
  change : pull A = transport chart.g chart.U a
  uniform : A ∈ K
  base : ∃ u, D.Cuts u ∧
    ‖transport chart.g chart.U a 0 - (↑(∑ η, D.principal u η p):ℂ)‖ ≤ M * √h
  integral : z = C.chi 3 p • chart.integral a h

variable {D : Circuit 6 3} {C : Cutoff} {L h p M B : ℝ} {y : space 6}
    {K : Set 𝓢(Quadratic.E, ℂ)} {z : ℂ}

lemma stationaryTerm_sub (h : ℝ) (v w : ℂ) :
    ‖stationaryTerm h v - stationaryTerm h w‖ = √(2*π*h) * ‖v-w‖ := by
  rw [stationaryTerm,stationaryTerm,← smul_sub,← mul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity),norm_mul,norm_phase,one_mul]

theorem Window.bound (W : Window D C L h p y K M z) (hh : 0 < h) (hu : h ≤ 1)
    (hb : 0 ≤ B) (hB : ∀ a ∈ K, major (fourierNormal a) ≤ B) :
    ‖z - leadingDensity D C h (flightShift D L h y) p‖ ≤
      |C.chi 3 p| * (√(2*π) * (B+M) * h) := by
  obtain ⟨u,hcut,he⟩ := W.base
  have hs := W.chart.stationary W.a W.A W.change hh
  have hph : p * ((∑ i, lengths D (h • y) i) - ∑ i, W.T i) / h =
      p * flightShift D L h y := by
    rw [W.elapsed,flightShift,mul_div_assoc]
    rfl
  rw [hph] at hs
  have hw : leadingDensity D C h (flightShift D L h y) p =
      C.chi 3 p • (phase (p*flightShift D L h y) *
        stationaryTerm h (↑(∑ η, D.principal u η p):ℂ)) := by
    rw [leadingDensity,← D.principal_eq hcut C p,Complex.ofReal_mul]
    simp only [stationaryTerm,Complex.real_smul]
    ring
  rw [W.integral,hw,← smul_sub,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hs le_rfl).trans ?_)
  rw [← mul_sub,norm_mul,norm_phase,one_mul,stationaryTerm_sub,← mul_add]
  have hh' : h ≤ √h := by nlinarith [sq_sqrt hh.le,sqrt_nonneg h]
  have hx := (mul_le_mul_of_nonneg_left (hB _ W.uniform) hh.le).trans
    (mul_le_mul_of_nonneg_right hh' hb)
  refine (mul_le_mul_of_nonneg_left (add_le_add hx he) (by positivity)).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact le_of_eq (by linear_combination (√(2*π)*(B+M)) * (Real.sq_sqrt hh.le))

end Polygon.Hexagon.Packet
