import Polygon.OrbitWordParamWindow

/-! # Pointwise estimate in a propagation window -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

variable {n : ℕ} [NeZero n]

open scoped SchwartzMap

def leadingDensity (D : Circuit n (m+1)) (C : Cutoff) (h v p : ℝ) : ℂ :=
  phase (p*v) * stationaryTerm m h (↑(D.W * C.band.weight p))

def flightShift (D : Circuit n (m+1)) (L h : ℝ) (y : space n) :=
  (totalLength D.legs (h • y) - L) / h

structure Window (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (K : Set 𝓢(E m, ℂ)) (M : ℝ) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  chart : Chart (lengths D (h • y)) T s p
  a : V m → ℂ
  A : 𝓢(E m, ℂ)
  change : pull A = transport chart.g chart.U a
  uniform : A ∈ K
  base : ∃ u, D.Cuts u ∧
    ‖transport chart.g chart.U a 0 - (↑(∑ η, D.principal u η p):ℂ)‖ ≤ M * √h
  integral : z = C.chi (m+1) p • chart.integral a h

variable {D : Circuit n (m+1)} {C : Cutoff} {L h p M B : ℝ} {y : space n}
    {K : Set 𝓢(E m, ℂ)} {z : ℂ}

lemma stationaryTerm_sub (m : ℕ) {h : ℝ} (hh : 0 < h) (v w : ℂ) :
    ‖stationaryTerm m h v - stationaryTerm m h w‖ = amplitude m h * ‖v-w‖ := by
  rw [stationaryTerm,stationaryTerm,← smul_sub,← mul_sub,norm_smul,
    Real.norm_of_nonneg (amplitude_pos m hh).le,norm_mul,norm_phase,one_mul]

theorem Window.bound (W : Window D C L h p y K M z) (hh : 0 < h) (hu : h ≤ 1)
    (hb : 0 ≤ B) (hB : ∀ a ∈ K, major (fourierNormal a) ≤ B) :
    ‖z - leadingDensity D C h (flightShift D L h y) p‖ ≤
      |C.chi (m+1) p| * ((2*π)^(((m:ℝ)+1)/2-1) * (B+M) * h^(((m:ℝ)+1)/2-1/2)) := by
  obtain ⟨u,hcut,he⟩ := W.base
  have hs := W.chart.stationary W.a W.A W.change hh
  have hph : p * ((∑ i, lengths D (h • y) i) - ∑ i, W.T i) / h =
      p * flightShift D L h y := by
    rw [W.elapsed,flightShift,mul_div_assoc]
    rfl
  rw [hph] at hs
  have hw : leadingDensity D C h (flightShift D L h y) p =
      C.chi (m+1) p • (phase (p*flightShift D L h y) *
        stationaryTerm m h (↑(∑ η, D.principal u η p):ℂ)) := by
    rw [leadingDensity,← D.principal_eq hcut C p,Complex.ofReal_mul]
    simp only [stationaryTerm,Complex.real_smul]
    ring
  rw [W.integral,hw,← smul_sub,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hs le_rfl).trans ?_)
  rw [← mul_sub,norm_mul,norm_phase,one_mul,stationaryTerm_sub m hh,← mul_add]
  have hh' : h ≤ √h := by nlinarith [sq_sqrt hh.le,sqrt_nonneg h]
  have hx := (mul_le_mul_of_nonneg_left (hB _ W.uniform) hh.le).trans
    (mul_le_mul_of_nonneg_right hh' hb)
  refine (mul_le_mul_of_nonneg_left (add_le_add hx he) (amplitude_pos m hh).le).trans ?_
  rw [amplitude,Real.mul_rpow (by positivity) hh.le,Real.sqrt_eq_rpow,
    show ((m:ℝ)+1)/2-1/2 = ((m:ℝ)+1)/2-1+1/2 by ring,Real.rpow_add hh]
  exact le_of_eq (by ring)

end Polygon.Transfer.NormalForm
