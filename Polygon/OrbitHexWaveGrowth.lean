import Polygon.OrbitHexWaveComponents
import Polygon.OrbitHexWaveFiniteWaves

/-! The weighted propagation estimate extends to arbitrary L² data by
taking the finite Fourier sums in the physical Dirichlet basis. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Spectral Finset

variable (K : Body) (r : ℂ →L[ℝ] ℝ)

def truncate (v : Mass K) (n : ℕ) := ∑ i ∈ range n, (basis K).repr v i • basis K i

lemma truncate_tendsto (v : Mass K) : Tendsto (truncate K v) atTop (𝓝 v) :=
  ((basis K).hasSum_repr v).tendsto_sum_nat

lemma cosine_component (v : Mass K) (n : ℕ) (t : ℝ) :
    part K r (propagate K t (truncate K v n)) =
      cosine K (fun i => r ((basis K).repr v i)) (range n) t := by
  simp only [truncate,map_sum,map_smul,propagate_basis,smul_smul,part_basis,
    mul_comm ((basis K).repr v _),← Complex.real_smul,map_smul,smul_eq_mul,cosine]

variable {f : Plane → ℝ} (B : Multiplier f)

lemma mass_continuous : Continuous (mass B) :=
  continuous_id.inner (value B).continuous

theorem propagation_bound (hf : Trials.Smooth f) {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ x, 0 ≤ 1+f x) (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ a * (1+f x))
    (v : Mass K) (t : ℝ) :
    mass B (part K r (propagate K t v)) ≤ Real.exp (a*|t|) * mass B (part K r v) := by
  have hm := (mass_continuous B).comp (part K r).continuous
  have hx := (hm.comp (propagate K t).continuous).continuousAt.tendsto.comp
    (truncate_tendsto K v)
  have hy := hm.continuousAt.tendsto.comp (truncate_tendsto K v)
  refine le_of_tendsto_of_tendsto hx (hy.const_mul (Real.exp (a*|t|))) ?_
  filter_upwards with n
  have hc := cosine_bound K (fun i => r ((basis K).repr v i)) (range n) B hf ha hw hd
    (abs_nonneg t)
  rw [← cosine_component,← cosine_component,propagate_zero,propagate_abs] at hc
  exact hc

end Polygon.Hexagon.Packet.Energy
