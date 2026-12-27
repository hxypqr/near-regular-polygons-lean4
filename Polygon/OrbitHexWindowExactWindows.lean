import Polygon.OrbitHexWindowExactLocal

/-! # Weighted stationary charts for individual image contributions

The basepoint factor is retained inside the normal amplitude so it can
vanish or change sign without division. -/
noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
open scoped SchwartzMap
variable {m n : ℕ} [NeZero n]

structure WeightedChart (D : Circuit n (m+1)) (C : Cutoff) (L h p : ℝ) (y : space n)
    (K : Set 𝓢(E m, ℂ)) (M w : ℝ) (z : ℂ) where
  T : Arms m
  elapsed : ∑ i, T i = L
  s : Arms m
  chart : Chart (lengths D (h • y)) T s p
  a : V m → ℂ
  A : 𝓢(E m, ℂ)
  change : pull A = transport chart.g chart.U a
  uniform : A ∈ K
  base : ∃ u, D.Cuts u ∧
    ‖transport chart.g chart.U a 0 - w • (↑(∑ η, D.principal u η p):ℂ)‖ ≤ M * √h
  integral : z = C.chi (m+1) p • chart.integral a h

variable {D : Circuit n (m+1)} {C : Cutoff} {L h p M B w : ℝ} {y : space n}
    {K : Set 𝓢(E m, ℂ)} {z : ℂ}

theorem WeightedChart.bound (W : WeightedChart D C L h p y K M w z) (hh : 0 < h) (hu : h ≤ 1)
    (hb : 0 ≤ B) (hB : ∀ a ∈ K, major (fourierNormal a) ≤ B) :
    ‖z - w • leadingDensity D C h (flightShift D L h y) p‖ ≤
      |C.chi (m+1) p| * ((2*π)^(((m:ℝ)+1)/2-1) * (B+M) * h^(((m:ℝ)+1)/2-1/2)) := by
  obtain ⟨u,hcut,he⟩ := W.base
  have hs := W.chart.stationary W.a W.A W.change hh
  have hph : p * ((∑ i, lengths D (h • y) i) - ∑ i, W.T i) / h =
      p * flightShift D L h y := by
    rw [W.elapsed,flightShift,mul_div_assoc]
    rfl
  rw [hph] at hs
  have hw : w • leadingDensity D C h (flightShift D L h y) p =
      C.chi (m+1) p • (phase (p*flightShift D L h y) *
        stationaryTerm m h (w • (↑(∑ η, D.principal u η p):ℂ))) := by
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

namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Hexagon Hexagon.Packet Hexagon.Physical OrbitMark
open scoped SchwartzMap

theorem ImageDensity.of_charts {j : Fin 12} {i : Fin 48} {C : Cutoff} {x : space 6}
    {w : ℝ → ℝ} {f : ℝ → ℝ → ℂ} {K : Set 𝓢(E 2, ℂ)} {M : ℝ}
    (hM : 0 ≤ M) (hK : IsCompact K)
    (hf : let A := Hexagon.Physical.family (trials_pos j)
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∃ F : ℝ → ℝ → ℂ,
        Admissible A.L F ∧ f h s = average A.L F ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 A.L), ∀ᵐ p : ℝ,
          (C.band.weight p = 0 ∧ F t p = 0) ∨
          Nonempty (WeightedChart (A.circuits i) C A.L h p (s • x) K M (w t) (F t p))) :
    ImageDensity j i C x w f := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((major_continuous (m:=2)).comp continuous_fourierNormal).continuousOn
  have hb : ∀ a ∈ K, major (fourierNormal a) ≤ |B| :=
    fun a ha => ((le_abs_self _).trans (hB _ ha)).trans (le_abs_self _)
  refine ⟨(2*π)^(((2:ℝ)+1)/2-1) * (|B|+M),?_⟩
  filter_upwards [hf,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h ht (hh : 0 < h) hu s hs
  obtain ⟨F,ha,he,hg⟩ := ht s hs
  refine ⟨F,ha,he,?_⟩
  filter_upwards [hg] with t ht'
  filter_upwards [ht'] with p hp
  rcases hp with ⟨hp,hz⟩ | W
  · simp [hz,leadingDensity,hp,Cutoff.chi,stationaryTerm]
  refine (W.some.bound hh hu.le (abs_nonneg B) hb).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_ge hh hu.le (by norm_num [target])

end Polygon.Transfer.NormalForm.Sectors

