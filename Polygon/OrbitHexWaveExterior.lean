import Polygon.OrbitHexWaveNonstationary
import Polygon.OrbitHexWaveLocal

/-! A nonlinear chart on a discarded region gains h^(1-α-β)
per integration by parts. In particular α = β = 7/16 allows
a loss of h^(-4) in the measure after forty steps. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Filter Topology MeasureTheory
open scoped ContDiff

variable {a r : ℝ → ℂ} {p : ℝ → ℝ} {n : ℕ} {h A C α β m : ℝ}

lemma chart_scaled (ha : Amplitude a) (hr : ContDiff ℝ ∞ r) (hp : ContDiff ℝ ∞ p)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, r t * ↑(deriv p t) = 1) (hh : 0 < h) (hu : h ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hn : 1 ≤ (1 - α - β)*n - m)
    (ua : Jets a n (A / h^m) (1/h^α)) (ur : Jets r n (C / h^β) (1/h^α)) :
    ‖chart a p h‖ ≤ A * (2^n * C)^n * h := by
  refine (chart_bound ha hr hp he hh ua ur (by positivity)
    (by positivity) (by positivity)).trans ?_
  have hs : h^((1-α-β)*n-m) ≤ h := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hu hn
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A * (2^n * C)^n))
  rw [Real.rpow_sub hh,Real.rpow_mul_natCast hh.le,Real.rpow_sub hh,
    Real.rpow_sub hh,Real.rpow_one]
  simp only [mul_pow,div_pow,one_pow]
  ring

structure Exterior (X : Type) [MeasurableSpace X] (f : ℝ → ℝ → ℂ) where
  μ : Measure X
  weight : X → ℝ
  pos : ∀ x, 0 ≤ weight x
  integrable : Integrable weight μ
  order : ℕ
  loss : ℝ
  α : ℝ
  β : ℝ
  C : ℝ
  hC : 0 ≤ C
  enough : 1 ≤ (1 - α - β)*order - loss
  charts : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ (u : X → ℝ → ℂ) (v : X → ℝ → ℝ),
      f h s = (∫ x, chart (u x) (v x) h ∂μ) ∧
        ∀ᵐ x ∂μ, ∃ r : ℝ → ℂ, Amplitude (u x) ∧ ContDiff ℝ ∞ (v x) ∧
          ContDiff ℝ ∞ r ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, r t * ↑(deriv (v x) t) = 1) ∧
          Jets (u x) order (weight x / h^loss) (1/h^α) ∧
          Jets r order (C / h^β) (1/h^α)

theorem Exterior.rate {X : Type} [MeasurableSpace X] {f : ℝ → ℝ → ℂ} (G : Exterior X f) :
    Rate 1 f := by
  refine ⟨(∫ x, G.weight x ∂G.μ) * (2^G.order * G.C)^G.order,?_⟩
  filter_upwards [G.charts,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hf hh hu s hs
  change 0 < h at hh
  obtain ⟨u,v,he,hx⟩ := hf s hs
  rw [he,Real.rpow_one,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((G.integrable.mul_const _).mul_const _) ?_
  filter_upwards [hx] with x hx'
  obtain ⟨r,ha,hp,hr,he',ua,ur⟩ := hx'
  exact chart_scaled ha hr hp he' hh hu.le (G.pos x) G.hC G.enough ua ur

end Polygon.Hexagon.Packet.Strict
