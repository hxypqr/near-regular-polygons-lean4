import Polygon.OrbitHexWaveRadial
import Polygon.OrbitHexWaveLocal

/-! Excluded charts in a nonstationary frequency direction. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Filter Topology

variable {a : ℝ → ℂ} {C c q h β γ : ℝ} {n : ℕ}

lemma pulse_power (ha : Amplitude a) (q : ℝ) (n : ℕ) :
    Amplitude (iteratedDeriv n a) ∧
      ‖pulse (iteratedDeriv n a) q‖ = |q|^n * ‖pulse a q‖ := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ⟨ih.1.derivative, by rw [pulse_step ih.1,ih.2,pow_succ',mul_assoc]⟩

theorem pulse_gap (ha : Amplitude a) (hh : 0 < h) (hu : h ≤ 1) (hc : 0 < c)
    (hC : 0 ≤ C) (hn : 1 ≤ γ*n - β) (hq : c / h^γ ≤ |q|)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedDeriv n a t‖ ≤ C / h^β) :
    ‖pulse a q‖ ≤ C / c^n * h := by
  have he := pulse_bound q hb
  rw [(pulse_power ha q n).2] at he
  have hs : h^(γ*n - β) ≤ h := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hu hn
  refine le_trans (b := C / c^n * h^(γ*n - β)) ?_
    (mul_le_mul_of_nonneg_left hs (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (c / h^γ)^n)
  refine ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hq n) (norm_nonneg _)).trans he).trans (le_of_eq ?_)
  rw [div_pow,Real.rpow_sub hh,Real.rpow_mul_natCast hh.le]
  field_simp

structure Gap (X : Type) [MeasurableSpace X] (f : ℝ → ℝ → ℂ) where
  μ : Measure X
  weight : X → ℝ
  pos : ∀ x, 0 ≤ weight x
  integrable : Integrable weight μ
  order : ℕ
  loss : ℝ
  gain : ℝ
  c : ℝ
  hc : 0 < c
  enough : 1 ≤ gain*order - loss
  charts : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ (u : X → ℝ → ℂ) (v : X → ℝ),
      f h s = (∫ x, pulse (u x) (v x) ∂μ) ∧
        ∀ᵐ x ∂μ, Amplitude (u x) ∧ c / h^gain ≤ |v x| ∧
          ∀ t ∈ Set.Icc (0:ℝ) 1, ‖iteratedDeriv order (u x) t‖ ≤ weight x / h^loss

theorem Gap.rate {X : Type} [MeasurableSpace X] {f : ℝ → ℝ → ℂ} (G : Gap X f) : Rate 1 f := by
  refine ⟨(∫ x, G.weight x ∂G.μ) / G.c^G.order,?_⟩
  filter_upwards [G.charts,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hf hh hu s hs
  change 0 < h at hh
  obtain ⟨u,v,he,hx⟩ := hf s hs
  rw [he,Real.rpow_one,← integral_div,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((G.integrable.div_const _).mul_const _) ?_
  filter_upwards [hx] with x hx'
  exact pulse_gap hx'.1 hh hu.le G.hc (G.pos x) G.enough hx'.2.1 hx'.2.2

end Polygon.Hexagon.Packet.Strict
