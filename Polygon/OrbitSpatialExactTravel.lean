import Polygon.OrbitSpatialExactNormal

/-! # Exact square-root lengths of direct and corner links in physical frames -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory MeasurableEquiv
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {k : ℕ}

open Shear.Billiard.Angular

theorem frame_travel (E : Plane ≃ᵢ Plane) (x y : Plane) (hx : E y ≠ x) :
    let v := unitDir (E y-x)
    let w := unitDir (y-E.symm x)
    ∃ b : ℝ, b^2 = 1 ∧ ∀ s t a c : ℝ,
      dist (E (y + (t • w + c • perpendicular w))) (x + (s • v + a • perpendicular v)) =
        √((dist (E y) x + t - s)^2 + (b*c - a)^2) := by
  intro v w
  obtain ⟨he,b,hb,ht⟩ := transport_frame E x y hx
  have hv : ‖v‖ = 1 := unit_norm (sub_ne_zero.mpr hx)
  have hm : dist (E y) x • v = E y - x := by rw [dist_eq_norm]; exact Shear.Billiard.Angular.radial _
  refine ⟨b,hb,fun s t a c => ?_⟩
  rw [frame_add,map_add,map_smul,map_smul,he,ht,dist_eq_norm,← frame_norm hv]
  congr 1
  dsimp only [v] at *
  rw [sub_smul,add_smul,hm]
  module

theorem frame_inward (x c : Plane) (hx : x ≠ c) (s a : ℝ) :
    let v := unitDir (x-c)
    dist (x+(s • v + a • perpendicular v)) c = √((dist x c + s)^2 + a^2) := by
  intro v
  have hv : ‖v‖ = 1 := unit_norm (sub_ne_zero.mpr hx)
  rw [dist_eq_norm,← frame_norm hv,add_smul,dist_eq_norm,show ‖x-c‖ • v = x-c from Shear.Billiard.Angular.radial _]
  congr 1
  abel

theorem frame_outward (x c : Plane) (hx : x ≠ c) (s a : ℝ) :
    let v := unitDir (c-x)
    dist (x+(s • v + a • perpendicular v)) c = √((dist x c - s)^2 + a^2) := by
  intro v
  have hv : ‖v‖ = 1 := unit_norm (sub_ne_zero.mpr hx.symm)
  rw [dist_eq_norm,← neg_sq (dist x c - s),← frame_norm hv]
  congr 1
  rw [neg_smul,sub_smul,dist_comm x c,dist_eq_norm,show ‖c-x‖ • v = c-x from Shear.Billiard.Angular.radial _]
  abel

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
