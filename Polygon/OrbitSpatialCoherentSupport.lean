import Polygon.OrbitHexWaveSommerfeldMaskInside
import Polygon.OrbitSpatialCoherentBand

/-! # Location of the actual rejected amplitude, including its closed support -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail Tail.Fan OrbitMark Shear.Billiard.Angular CutOrder
namespace Profile
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body} {h : ℝ}
    (G : Profile) (c : Plane)

lemma rejected_point (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    {y : Plane} (hy : G.interiorEnvelope c h (A.m j) u K y ≠ 0) :
    let p := c+√h • y
    p ∈ A.supports j ∧ p ∈ interior K.pts ∧ u.f p ≠ 1 ∧ dist p c ≤ √h := by
  have hp : c+√h • y ∈ interior K.pts := by
    by_contra hx
    exact hy (Set.indicator_of_notMem (s:={w : Plane | c+√h • w ∈ interior K.pts}) hx _)
  have he : G.envelope c h (A.m j) u y ≠ 0 := by
    intro he
    exact hy (by simp [interiorEnvelope,hp,he])
  obtain ⟨hb,hm,_⟩ := G.envelope_support c hg H j he
  refine ⟨hm,hp,?_,?_⟩
  · intro hw
    exact he (by simp [envelope,outsideWeight,hw])
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) hb.le

lemma rejected_support (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count) :
    tsupport (G.interiorEnvelope c h (A.m j) u K) ⊆
      (fun y => c+√h • y) ⁻¹' A.supports j := by
  apply closure_minimal
  · exact fun y hy => (G.rejected_point c hg H j hy).1
  exact (isClosed_tsupport _).preimage (by fun_prop)

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
