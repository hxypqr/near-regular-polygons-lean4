import Polygon.OrbitHexWaveLocal

/-! Descent from the pointwise principal symbol on the critical
manifold. The cut may depend on both the origin and the frequency.
The length factor comes from integration over the original basepoints. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology MeasureTheory Transfer OrbitMark

def center (C : Cutoff) (D : Circuit 6 3) (L h : ℝ) (y : space 6) :=
  L • (D.W • profile C ((totalLength D.legs (h • y)-L)/h))

def phased (v : ℝ) (f : ℝ → ℂ) (ρ : ℝ) := f ρ * phase (ρ*v)

lemma integrate_density {C : Cutoff} {D : Circuit 6 3} {f : ℝ → ℂ} {g : ℝ → ℝ}
    (v : ℝ) (hi : Integrable (phased v f)) (hg : Integrable g)
    (hf : ∀ ρ, ∃ u, D.Cuts u ∧ ‖f ρ - (↑(C.chi 3 ρ * ∑ η, D.principal u η ρ):ℂ)‖ ≤ g ρ) :
    ‖(∫ ρ, phased v f ρ) - D.W • profile C v‖ ≤ ∫ ρ, g ρ := by
  have hp : Integrable (fun ρ => D.W • C.band.weight ρ • phase (ρ*v)) :=
    (profile_integrable C v).smul D.W
  rw [profile,← integral_smul,← integral_sub hi hp]
  apply norm_integral_le_of_norm_le hg
  filter_upwards with ρ
  obtain ⟨u,hu,h⟩ := hf ρ
  rw [D.principal_eq hu C] at h
  rw [phased,smul_smul,Complex.real_smul,← sub_mul,norm_mul,norm_phase,mul_one]
  exact h

structure Origin (C : Cutoff) (D : Circuit 6 3) (L : ℝ) (x : space 6) (a : ℝ → ℝ → ℂ) where
  density : ℝ → ℝ → ℝ → ℝ → ℂ
  envelope : ℝ → ℝ
  integ : Integrable envelope
  symbol : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    let v := (totalLength D.legs (h • s • x)-L)/h
    let G := fun t => ∫ ρ, phased v (density h s t) ρ
    a h s = (∫ t in Set.Icc 0 L, G t) ∧ IntegrableOn G (Set.Icc 0 L) ∧
      ∀ t ∈ Set.Icc 0 L, Integrable (phased v (density h s t)) ∧
        ∀ ρ, ∃ u, D.Cuts u ∧
          ‖density h s t ρ - (↑(C.chi 3 ρ * ∑ η, D.principal u η ρ):ℂ)‖ ≤ √h * envelope ρ

theorem Origin.estimate {C : Cutoff} {D : Circuit 6 3} {L : ℝ} {x : space 6}
    {a : ℝ → ℝ → ℂ} (T : Origin C D L x a) (hL : 0 < L) :
    Rate (1/2) (fun h s => a h s - center C D L h (s • x)) := by
  refine ⟨L * ∫ ρ, T.envelope ρ,?_⟩
  filter_upwards [T.symbol] with h hh s hs
  obtain ⟨he,hi,ht⟩ := hh s hs
  let v := (totalLength D.legs (h • s • x)-L)/h
  let G := fun t => ∫ ρ, phased v (T.density h s t) ρ
  let B := D.W • profile C v
  have hb : (∫ _ in Set.Icc 0 L, B) = L • B := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero]
  rw [he]
  change ‖(∫ t in Set.Icc 0 L, G t) - L • B‖ ≤ _
  rw [← hb,← integral_sub hi (integrableOn_const (measure_Icc_lt_top.ne))]
  have hg : Integrable (fun ρ => √h * T.envelope ρ) := T.integ.const_mul _
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (s:=Set.Icc 0 L) (C:=∫ ρ, √h * T.envelope ρ)
      (measure_Icc_lt_top.ne)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
    exact integrate_density v (ht t ht').1 hg (ht t ht').2
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hL.le,sub_zero,smul_eq_mul,
      integral_const_mul,sqrt_eq_rpow]
    exact le_of_eq (by ring)

end Polygon.Hexagon.Packet
