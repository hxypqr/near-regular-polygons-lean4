import Polygon.OrbitWordParamConeRadialAction
import Polygon.OrbitWordParamConeSlotPlane
import Polygon.OrbitWordParamConeScaling

/-! # Fixed direct labels and an angular, radius-independent density for all sector sheets -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet


variable {r s h p T w ψ a b : ℝ}

open CornerRate.Sector CornerRate.Angle.Sommerfeld
namespace Slab
variable (W : Slab) {ω δ : ℝ} {x y : Plane}


def illuminated (ω ψ : ℝ) := lit ((ω,ψ),(1,1))

lemma mem_illuminated (hω : 0 < ω) (j : ℤ) :
    j ∈ illuminated ω ψ ↔ |ψ + 2*j*ω| < π :=
  mem_lit (x:=((ω,ψ),(1,1))) hω j

def radialRay (ω ψ r s h p t : ℝ) :=
  (∑ j ∈ illuminated ω ψ, W.planar (imageDistance r s (ψ + 2*j*ω)) h p t) +
    ∫ u in Ioi (0:ℝ), (Radial.weight ω ψ u:ℂ) * W.planar (Radial.length r s u) h p t

lemma radial_integrable (hω : ω ∈ Ioc (0:ℝ) π) (ψ r s h p t : ℝ) :
    IntegrableOn (fun u => (Radial.weight ω ψ u : ℂ) * W.planar (Radial.length r s u) h p t)
      (Ioi (0:ℝ)) := by
  obtain ⟨M,hM,he⟩ := W.planar_cost
  have hi : IntegrableOn (fun u => (Radial.weight ω ψ u:ℂ)) (Ioi (0:ℝ)) := (Radial.mass hω ψ).1.ofReal
  have hj := W.planar_meas (Radial.length_cont r s).measurable
    (q:=fun _ => p) measurable_const h t
  refine (hi.norm.mul_const (M*(1+|p/h|))).mono'
    (hi.aestronglyMeasurable.mul hj.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (he _ (Radial.length_nonneg _ _ _) _ _ _) (norm_nonneg _)

lemma ray_exact (hω : ω ∈ Ioc (0:ℝ) π) (hr : 0 < r) (hs : 0 < s)
    (ψ h p t : ℝ) :
    (W.test h p t).action (retarded ω ψ r s) = W.radialRay ω ψ r s h p t := by
  have hl : lit ((ω,ψ),(r,s)) = illuminated ω ψ := by
    ext i
    rw [mem_lit (x:=((ω,ψ),(r,s))) hω.1,mem_illuminated hω.1]
    rfl
  have he := W.reflected_eq (x:=((ω,ψ),(r,s))) hω.1 h p t
  rw [hl] at he
  rw [Test.action_retarded _ hω.1 hr hs,Radial.action_diffractive _ hr hs hω,radialRay]
  exact congrArg (· + (∫ u in Ioi (0:ℝ), (Radial.weight ω ψ u : ℂ) *
    W.planar (Radial.length r s u) h p t)) he

def radialPair (δ α β r s h p t : ℝ) :=
  W.radialRay (π-δ) (α-β) r s h p t - W.radialRay (π-δ) (α+β) r s h p t

theorem sector_exact (hd : δ ∈ Ioo (0:ℝ) π) (hx : x ∈ Sector.cone δ)
    (hy : y ∈ Sector.cone δ) (h p t : ℝ) :
    (W.test h p t).weakKernel δ x y =
      W.radialPair δ (azimuth x) (azimuth y) ‖x‖ ‖y‖ h p t := by
  have hω : π-δ ∈ Ioc (0:ℝ) π := ⟨sub_pos.mpr hd.2,sub_le_self _ hd.1.le⟩
  rw [Test.weak_pair_split _ hd hx hy,
    W.ray_exact hω (azimuth_data hd hx).1 (azimuth_data hd hy).1,
    W.ray_exact hω (azimuth_data hd hx).1 (azimuth_data hd hy).1]
  rfl

theorem sector_scale (hd : δ ∈ Ioo (0:ℝ) π) (hx : x ∈ Sector.cone δ)
    (hy : y ∈ Sector.cone δ) (hr : 0 < r) (hs : 0 < s) (h p t : ℝ) :
    (W.test h p t).weakKernel δ (r • x) (s • y) =
      W.radialPair δ (azimuth x) (azimuth y) (r*‖x‖) (s*‖y‖) h p t := by
  rw [W.sector_exact hd ((cone_scale δ hr _).mpr hx) ((cone_scale δ hs _).mpr hy),
    azimuth_scale hr,azimuth_scale hs,norm_smul,norm_smul,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hs.le]

end Slab


end Polygon.Transfer.NormalForm.Cone
