import Polygon.OrbitSpatialExactFrame

/-! # The transverse coordinate under development of a reflected image -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory MeasurableEquiv
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {k : ℕ}

open Shear.Billiard.Angular

lemma frame_square {v : Plane} (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • v + b • perpendicular v‖^2 = a^2+b^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    perpendicular_orthogonal,mul_pow,mul_pow,perpendicular_norm,hv]
  simp [Real.norm_eq_abs]

lemma frame_norm {v : Plane} (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • v + b • perpendicular v‖ = √(a^2+b^2) := by
  rw [← frame_square hv,Real.sqrt_sq (norm_nonneg _)]

lemma only_normal {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖^2 = 1)
    (ho : inner ℝ v w = 0) : ∃ b : ℝ, b^2 = 1 ∧ w = b • perpendicular v := by
  obtain ⟨x,hx⟩ := ((axes v hv).toLinearIsometryEquiv rfl).surjective w
  change x 0 • v + x 1 • perpendicular v = w at hx
  rw [← hx,inner_add_right,real_inner_smul_right,real_inner_smul_right,perpendicular_orthogonal,
    real_inner_self_eq_norm_sq,hv] at ho
  have he : x 0 = 0 := by simpa using ho
  rw [← hx,frame_square hv,he] at hw
  exact ⟨x 1,by simpa using hw,by simpa [he] using hx.symm⟩

lemma transport_frame (E : Plane ≃ᵢ Plane) (x y : Plane) (hx : E y ≠ x) :
    let v := unitDir (E y-x)
    let w := unitDir (y-E.symm x)
    let L := E.toRealLinearIsometryEquiv
    L w = v ∧ ∃ b : ℝ, b^2 = 1 ∧ L (perpendicular w) = b • perpendicular v := by
  intro v w L
  have he : L (y-E.symm x) = E y-x := by
    simp only [L,map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,E.apply_symm_apply]
    abel
  have ht : L w = v := by
    unfold w v unitDir
    rw [map_smul,he,← he,L.norm_map]
  have hv : ‖v‖ = 1 := unit_norm (sub_ne_zero.mpr hx)
  refine ⟨ht,only_normal hv ?_ ?_⟩
  · rw [L.norm_map,perpendicular_norm,← L.norm_map w,ht,hv,one_pow]
  rw [← ht,L.inner_map_map,perpendicular_orthogonal]

lemma frame_add (E : Plane ≃ᵢ Plane) (x y : Plane) :
    E (x+y) = E x + E.toRealLinearIsometryEquiv y := by
  have he := E.toRealLinearIsometryEquiv.map_add x y
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at he
  rw [sub_eq_iff_eq_add.mp he,IsometryEquiv.toRealLinearIsometryEquiv_apply]
  abel

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
