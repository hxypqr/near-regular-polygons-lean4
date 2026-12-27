import Polygon.OrbitHexWaveInversePhase
import Polygon.OrbitHexWaveExterior

/-! Discarded charts with a scalar lower bound on the phase gradient.
The amplitude may lose h^(-1/2) for each derivative while the phase
derivative has a gap of order h^(7/16). -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Filter Topology MeasureTheory
open scoped ContDiff

variable {X : Type} [MeasurableSpace X] {f : ℝ → ℝ → ℂ}

structure Clearance (X : Type) [MeasurableSpace X] (f : ℝ → ℝ → ℂ) where
  μ : Measure X
  weight : X → ℝ
  pos : ∀ x, 0 ≤ weight x
  integrable : Integrable weight μ
  order : ℕ
  loss : ℝ
  α : ℝ
  β : ℝ
  C : ℝ
  D : ℝ
  hC : 0 ≤ C
  hD : 0 < D
  beta : 0 ≤ β
  scales : β ≤ α
  enough : 1 ≤ (1 - α - β)*order - loss
  charts : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ (u : X → ℝ → ℂ) (v : X → ℝ → ℝ),
      f h s = (∫ x, chart (u x) (v x) h ∂μ) ∧
        ∀ᵐ x ∂μ, Amplitude (u x) ∧ ContDiff ℝ ∞ (v x) ∧
          (∀ t ∈ Set.Icc (0:ℝ) 1, h^β ≤ |deriv (v x) t| * D) ∧
          (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, 1 ≤ i → i ≤ order →
            |iteratedDeriv (i+1) (v x) t| ≤ C) ∧
          Jets (u x) order (weight x / h^loss) (1/h^α)

def Clearance.exterior (G : Clearance X f) : Exterior X f where
  μ := G.μ
  weight := G.weight
  pos := G.pos
  integrable := G.integrable
  order := G.order
  loss := G.loss
  α := G.α
  β := G.β
  C := G.D * growth G.order G.C G.D ^ G.order
  hC := mul_nonneg G.hD.le (pow_nonneg (zero_le_one.trans (growth_ge _ G.hC G.hD.le)) _)
  enough := G.enough
  charts := by
    filter_upwards [G.charts,self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
      with h hf hh hu s hs
    change 0 < h at hh
    obtain ⟨u,v,he,hx⟩ := hf s hs
    refine ⟨u,v,he,?_⟩
    filter_upwards [hx] with x hx'
    obtain ⟨ha,hp,hg,hb,hj⟩ := hx'
    have hR : 1 ≤ 1/h^G.β :=
      one_le_div (by positivity) |>.mpr (Real.rpow_le_one hh.le hu.le G.beta)
    have hgap (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        1 ≤ |deriv (v x) t| * (G.D * (1 / h^G.β)) := by
      rw [← mul_assoc,← mul_div_assoc,mul_one]
      exact (one_le_div (by positivity)).mpr (hg _ ht)
    obtain ⟨r,hr,hr',hm⟩ := smooth_inverse hp G.hD hR G.hC hgap hb
    refine ⟨r,ha,hp,hr,hr',hj,?_⟩
    intro i hi t ht
    refine (hm i hi t ht).trans ?_
    rw [← mul_div_assoc,mul_one]
    have hle : 1 / h^G.β ≤ 1 / h^G.α :=
      one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_ge hh hu.le G.scales)
    have hd := G.hD
    have hu' := growth_ge G.order G.hC G.hD.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle i) (by positivity)

theorem Clearance.rate (G : Clearance X f) : Rate 1 f := G.exterior.rate

end Polygon.Hexagon.Packet.Strict
