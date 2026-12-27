import Polygon.OrbitSpatialCoherentLocal
import Polygon.OrbitHexWaveSommerfeldDirectionsScale

/-! # Insert an unscaled physical symbol with derivatives controlled only on the packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open scoped ContDiff
variable {a f : Plane → ℂ} {d : ℕ} {M L h : ℝ}

theorem BallJets.zoom_mul (ha : BallJets a d M) (x : Plane)
    (hh : h ∈ Ioc (0:ℝ) 1) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hf : ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ f (x+√h • y) ∧
      ∀ k ≤ d, ‖iteratedFDeriv ℝ k f (x+√h • y)‖ ≤ L) :
    BallJets (fun y => f (x+√h • y) * a y) d (2^d * L * M) := by
  refine ha.multiply (fun y hy => (hf y hy).1.comp y
    (show ContDiffAt ℝ ∞ (fun u => x+√h • u) y by fun_prop)) ?_ hl hm
  intro k hk y hy
  rw [Annulus.norm_rescale (Real.sqrt_pos.mpr hh.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sqrt_nonneg h)
    (Real.sqrt_le_one.mpr hh.2))).trans ((hf y hy).2 k hk)

end Polygon.Transfer.NormalForm.Sectors.Coherent
