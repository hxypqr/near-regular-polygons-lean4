import Polygon.OrbitSpatialCoherentReject
import Polygon.OrbitHexWaveSommerfeldMaskAction

/-! # Exact spatial localization at both ends of a passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Tail Tail.Fan OrbitMark OrbitFactor CutOrder ContinuousLinearMap Shear.Billiard.Angular
variable {N : ℕ} [NeZero N] {A : Layout N} {R : ℝ}

omit [NeZero N] in
lemma far_left (G : Profile) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (he : Enclosed A R)
    {x : Plane} (hx : R+1 < ‖x‖) (ξ : Plane) (i : Fin A.count) (v : FilterMask)
    (T : Operators Ambient) :
    (T * reject (A.m i) v) ((G.dilate hh).scaled h x ξ) = 0 :=
  (congrArg T (far_reject G hg hh hu he hx ξ i v)).trans (map_zero _)

lemma far_right (G : Profile) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (he : Enclosed A R)
    {x : Plane} (hx : R+1 < ‖x‖) (ξ : Plane) (i : Fin A.count)
    {z : space N} {e : Fin N} {B a : ℝ} {D : ℕ → ℝ} {v : FilterMask}
    (hs : A.Smooth) (hv : Shear.Billiard.Angular.Screen z e B a D v) (T : Operators Ambient) :
    adjoint (reject (A.m i) v * T) ((G.dilate hh).scaled h x ξ) = 0 := by
  change adjoint ((reject (A.m i) v).comp T) _ = 0
  rw [adjoint_comp,hs.reject_adjoint hv i]
  exact far_left G hg hh hu he hx ξ i v (adjoint T)

end Polygon.Transfer.NormalForm.Sectors.Coherent
