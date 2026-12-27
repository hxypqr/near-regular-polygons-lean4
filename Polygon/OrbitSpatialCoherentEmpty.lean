import Polygon.OrbitHexWaveSommerfeldMaskAction

/-! # Empty intersections contribute zero to either packet test -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail CutOrder
variable {n : ℕ} {F : Layout n} {j : Fin F.count} {K : Body}

theorem rejected_empty (he : ¬(F.supports j ∩ interior K.pts).Nonempty)
    (u : FilterMask) (v : Ambient) (f : Plane → ℂ) :
    (∫ p in interior K.pts, f p * reject (F.m j) u v p) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (μ:=volume) (reject_ae (F.m j) u v)] with p hp hu
  have hz : (F.m j).f p = 0 := by
    by_contra hn
    exact he ⟨p,subset_closure hn,hp⟩
  simp [hu,outsideWeight,hz]

end Polygon.Transfer.NormalForm.Sectors.Coherent
