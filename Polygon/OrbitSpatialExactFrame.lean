import Polygon.OrbitSpatialExactPack

/-! # Splitting each physical sample into along-track and perpendicular coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory MeasurableEquiv
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {k : ℕ}

def perpendicular (v : Plane) : Plane := !₂[-v 1,v 0]

theorem perpendicular_orthogonal (v : Plane) : inner ℝ v (perpendicular v) = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,perpendicular]
  ring

theorem perpendicular_norm (v : Plane) : ‖perpendicular v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,perpendicular,add_comm]

def axes (v : Plane) (hv : ‖v‖ = 1) : Plane →ₗᵢ[ℝ] Plane where
  toFun x := x 0 • v + x 1 • perpendicular v
  map_add' x y := by
    dsimp only [PiLp.add_apply]
    module
  map_smul' r x := by
    change (r*x 0) • v + (r*x 1) • perpendicular v = r • (x 0 • v + x 1 • perpendicular v)
    module
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖x 0 • v + x 1 • perpendicular v‖^2 = _
    rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      perpendicular_orthogonal,mul_pow,mul_pow,perpendicular_norm,hv,
      EuclideanSpace.real_norm_sq_eq x,Fin.sum_univ_two]
    simp [Real.norm_eq_abs]

def sample (c v : Plane) (hv : ‖v‖ = 1) : (ℝ × ℝ) ≃ᵐ Plane :=
  let e := (axes v hv).toLinearIsometryEquiv rfl
  ((finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
    e.toMeasurableEquiv).trans (MeasurableEquiv.addLeft c)

theorem sample_preserving (c v : Plane) (hv : ‖v‖ = 1) : MeasurePreserving (sample c v hv) :=
  (measurePreserving_add_left volume c).comp (((axes v hv).toLinearIsometryEquiv rfl).measurePreserving.comp
    ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm))

theorem sample_apply (c v : Plane) (hv : ‖v‖ = 1) (u z : ℝ) :
    sample c v hv (u,z) = c + (u • v + z • perpendicular v) := rfl

variable (X d : Fin (k+1) → Plane) (hd : ∀ i, ‖d i‖ = 1)

def spatialFrame (hd : ∀ i, ‖d i‖ = 1) : Vector k × Vector k ≃ᵐ (Fin (k+1) → Plane) :=
  (arrowProdEquivProdArrow ℝ ℝ _).symm.trans
    (piCongrRight fun i => sample (X i) (d i) (hd i))

theorem spatial_preserving (hd : ∀ i, ‖d i‖ = 1) : MeasurePreserving (spatialFrame X d hd) := by
  have hp : MeasurePreserving (piCongrRight (fun i => sample (X i) (d i) (hd i))) :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (f:=fun i => sample (X i) (d i) (hd i)) (fun i => sample_preserving _ _ _)
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (k+1))
    (fun _ => volume) (fun _ => volume)).symm _).trans hp

def frame (hd : ∀ i, ‖d i‖ = 1) : Variables k ≃ᵐ CycleSpace k :=
  prodAssoc.trans <| ((MeasurableEquiv.refl _).prodCongr prodComm).trans <|
    prodAssoc.symm.trans ((spatialFrame X d hd).prodCongr (MeasurableEquiv.refl _))

theorem frame_preserving (hd : ∀ i, ‖d i‖ = 1) : MeasurePreserving (frame X d hd) :=
  volume_preserving_prodAssoc.trans <| (prod_change (unchanged _) swap_preserving).trans <|
    (volume_preserving_prodAssoc.symm _).trans (prod_change (spatial_preserving X d hd) (unchanged _))

theorem frame_apply (hd : ∀ i, ‖d i‖ = 1) (u p z : Vector k) :
    frame X d hd ((u,p),z) = (fun i => X i + (u i • d i + z i • perpendicular (d i)),p) := rfl

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
