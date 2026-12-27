import Polygon.OrbitWordParamConeFinitePolar

/-! # The geometric exceptional sets in the physical plane are rays and circles -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector Construction
namespace Slab
variable {δ : ℝ} {x y : Plane}

def virtualSource (δ : ℝ) (x : Plane) (e : Bool) (j : ℤ) :=
  let α := azimuth x+2*j*(π-δ)
  Sector.point (if e then -α else α) (‖x‖^2)

lemma image_circle (hd : δ ∈ Ioo 0 π) (hy : y ∈ Sector.cone δ) (x : Plane)
    (e : Bool) (j : ℤ) :
    distanceAt (physicalRays δ x y e) j = dist y (virtualSource δ x e j) := by
  let α := azimuth x+2*j*(π-δ)
  let θ := if e then -α else α
  have h₁ : ‖virtualSource δ x e j‖^2 = ‖x‖^2 := point_norm θ (sq_nonneg _)
  have h₂ : inner ℝ y (virtualSource δ x e j) = ‖x‖*‖y‖*cos (θ-azimuth y) := by
    have he := congrArg (fun z => inner ℝ z (virtualSource δ x e j)) (azimuth_data hd hy).2.2
    change inner ℝ (Sector.point (azimuth y) (‖y‖^2)) (Sector.point θ (‖x‖^2)) =
      inner ℝ y (virtualSource δ x e j) at he
    rw [←he,Sector.point,Sector.point,xy_inner,xy_zero,xy_one,sqrt_sq (norm_nonneg _),
      sqrt_sq (norm_nonneg _),cos_sub]
    ring
  have h₃ : cos (θ-azimuth y) = cos (angleAt (physicalRays δ x y e) j) := by
    cases e
    · congr 1
      simp only [θ,α,angleAt,physicalRays,signedAngle,Bool.false_eq_true,if_false]
      ring
    rw [←cos_neg (θ-azimuth y)]
    congr 1
    simp only [θ,α,angleAt,physicalRays,signedAngle,if_true]
    ring
  have he : dist y (virtualSource δ x e j)^2 =
      ‖x‖^2+‖y‖^2-2*‖x‖*‖y‖*cos (angleAt (physicalRays δ x y e) j) := by
    rw [dist_eq_norm,norm_sub_sq_real,h₁,h₂,h₃]
    ring
  change √(‖x‖^2+‖y‖^2-2*‖x‖*‖y‖*cos (angleAt (physicalRays δ x y e) j)) = _
  rw [←he,sqrt_sq dist_nonneg]

lemma genuine_off (hd : δ ∈ Ioo 0 π) (hx : x ∈ Sector.cone δ) (T : ℝ)
    (hy : y ∈ Sector.cone δ) (hD : ‖x‖+‖y‖ ≠ T)
    (hr : ∀ (e : Bool) (j : ℤ), |angleAt (physicalRays δ x y e) j| ≠ π)
    (hc : ∀ (e : Bool) (j : ℤ), visible (physicalRays δ x y e) j →
      dist y (virtualSource δ x e j) ≠ T) : PhysicalDecay δ x y T := by
  refine polar_away (norm_pos_iff.mp (azimuth_data hd hx).1)
    (norm_pos_iff.mp (azimuth_data hd hy).1)
    (fun e => legal_of_no_grazing (sub_pos.mpr hd.2) (hr e))
    (fun e => ⟨hD,fun j hj => ?_⟩)
  rw [image_circle hd hy]
  exact hc e j hj

lemma distance_ne (x : Plane) (T : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), dist y x ≠ T := by
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_sphere volume x T)
  intro y hy
  exact not_not.mp hy

theorem almost_all (hd : δ ∈ Ioo 0 π) (hx : x ∈ Sector.cone δ) (T : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∈ Sector.cone δ → PhysicalDecay δ x y T := by
  have hω := sub_pos.mpr hd.2
  have hc : ∀ᵐ y ∂(volume : Measure Plane), ∀ (e : Bool) (j : ℤ),
      dist y (virtualSource δ x e j) ≠ T :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => distance_ne _ _
  filter_upwards [avoid_shift hd hω (azimuth x),distance_ne 0 (T-‖x‖),hc] with y hy h₀ h₁ hm
  rw [dist_zero_right] at h₀
  refine genuine_off hd hx T hm (by intro h;apply h₀;linarith) ?_ (fun e j _ => h₁ e j)
  intro e j
  have he : |angleAt (physicalRays δ x y e) j| =
      |imageAngle (π-δ) (signedAngle (azimuth x) (azimuth y) e) j| := by
    rw [imageAngle_eq hω]
    rfl
  rw [he]
  cases e
  · exact (hy hm).1 j
  exact (hy hm).2 j

end Slab


end Polygon.Transfer.NormalForm.Cone
