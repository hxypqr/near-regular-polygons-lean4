import Polygon.OrbitHexWaveSommerfeldMaskJets
import Polygon.OrbitSpatialCoherentNorm

/-! Exact rescaled coherent amplitude at either of the two rejected
packet interfaces. The envelope is supported in the fixed unit ball. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Profile
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body} {h : ℝ}
    (G : Profile) (c ξ : Plane)

def envelope (h : ℝ) (f u : FilterMask) (y : Plane) :=
  G.g y * outsideWeight f u (c+√h • y)

theorem envelope_support (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count) {y : Plane}
    (hy : G.envelope c h (A.m j) u y ≠ 0) :
    ‖y‖ < 1 ∧ c+√h • y ∈ A.supports j ∧ Outside z e B a (c+√h • y) := by
  unfold envelope at hy
  refine ⟨?_,outsideWeight_away H j (right_ne_zero_of_mul hy)⟩
  simpa only [Metric.mem_ball,dist_zero_right] using hg (left_ne_zero_of_mul hy)

theorem envelope_smooth (hg : ContDiff ℝ ∞ G.g) (hs : A.Smooth)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    (Hn : Tail.Fan.NormalData K z) :
    ContDiffOn ℝ ∞ (G.envelope c h (A.m j) u) {y | c+√h • y ∈ interior K.pts} := by
  refine hg.contDiffOn.mul ((hs.outsideWeight_smooth H Hn j).comp ?_ ?_)
  · exact (by fun_prop : ContDiff ℝ ∞ (fun y : Plane => c+√h • y)).contDiffOn
  exact fun _ hy => hy

theorem envelope_packet (hh : 0 < h) (hs : A.Smooth)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count) :
    ∀ᵐ p ∂volume,
      reject (A.m j) u ((G.dilate hh).scaled h c ξ) p =
        conj ((Real.fourierChar (-⟪p,(2*π*h)⁻¹ • ξ⟫_ℝ) : ℂ) *
          ↑((√h)⁻¹) * G.envelope c h (A.m j) u ((√h)⁻¹ • (p-c))) := by
  filter_upwards [reject_ae (A.m j) u ((G.dilate hh).scaled h c ξ),
    ((G.dilate hh).wave_mem c ((2*π*h)⁻¹ • ξ)).coeFn_toLp] with p hp he
  have hz : c + √h • ((√h)⁻¹ • (p-c)) = p := by
    rw [smul_inv_smul₀ (sqrt_pos.mpr hh).ne']
    abel
  obtain ⟨r,_,hr⟩ := hs.outsideWeight_real H j p
  rw [hp,scaled,packet,he,wave,envelope,hz,hr]
  simp only [dilate,map_mul,Complex.conj_ofReal]
  ring

lemma envelope_le (hs : A.Smooth) (H : Shear.Billiard.Angular.Screen z e B a D u)
    (j : Fin A.count) (y : Plane) : ‖G.envelope c h (A.m j) u y‖ ≤ ‖G.g y‖ := by
  obtain ⟨r,hr,he⟩ := hs.outsideWeight_real H j (c+√h • y)
  rw [envelope,norm_mul,he,Complex.norm_real,Real.norm_of_nonneg hr.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hr.2

end Polygon.Transfer.NormalForm.Sectors.Coherent.Profile

