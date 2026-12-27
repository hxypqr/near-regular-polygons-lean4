import Polygon.OrbitHexWaveClearance
import Polygon.OrbitHexWaveGap

/-! # Arbitrary decay exponents for nonstationary charts -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Strict
open scoped ContDiff

variable {X : Type} [MeasurableSpace X] {f : ℝ → ℝ → ℂ}

theorem gap_rate (G : Gap X f) : Rate (G.gain*G.order - G.loss) f := by
  refine ⟨(∫ x, G.weight x ∂G.μ) / G.c^G.order,?_⟩
  filter_upwards [G.charts,self_mem_nhdsWithin] with h hf hh s hs
  change 0 < h at hh
  obtain ⟨u,v,he,hx⟩ := hf s hs
  rw [he,← integral_div,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((G.integrable.div_const _).mul_const _) ?_
  filter_upwards [hx] with x hx'
  have hp := pulse_bound (v x) hx'.2.2
  rw [(pulse_power hx'.1 (v x) G.order).2] at hp
  have hc := G.hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (G.c / h^G.gain)^G.order)
  refine ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx'.2.1 G.order) (norm_nonneg _)).trans hp).trans
    (le_of_eq ?_)
  rw [div_pow,Real.rpow_sub hh,Real.rpow_mul_natCast hh.le]
  field_simp

theorem exterior_rate (G : Exterior X f) : Rate ((1-G.α-G.β)*G.order - G.loss) f := by
  refine ⟨(∫ x, G.weight x ∂G.μ) * (2^G.order * G.C)^G.order,?_⟩
  filter_upwards [G.charts,self_mem_nhdsWithin] with h hf hh s hs
  change 0 < h at hh
  obtain ⟨u,v,he,hx⟩ := hf s hs
  rw [he,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((G.integrable.mul_const _).mul_const _) ?_
  filter_upwards [hx] with x hx'
  obtain ⟨r,ha,hp,hr,he',ua,ur⟩ := hx'
  have hw := G.pos x
  have hc := G.hC
  refine (chart_bound ha hr hp he' hh ua ur (by positivity)
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_sub hh,Real.rpow_mul_natCast hh.le,Real.rpow_sub hh,
    Real.rpow_sub hh,Real.rpow_one]
  simp only [mul_pow,div_pow,one_pow]
  ring

theorem clearance_rate (G : Clearance X f) : Rate ((1-G.α-G.β)*G.order - G.loss) f :=
  exterior_rate G.exterior

end Polygon.Transfer.NormalForm
