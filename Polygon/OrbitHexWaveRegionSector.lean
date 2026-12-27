import Polygon.OrbitHexWaveRegionNormals
import Polygon.OrbitHexWaveRegionIdentity
import Polygon.OrbitAngleRotation

/-! Exact rotation and translation of a model kernel to the standard
sector. The two endpoints and the fluctuations of the entire pinned
path are transformed together. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Set Tail.Fan OrbitMark OrbitFactor
open CornerRate CornerRate.Construction Tangential
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma rotate_path (a : ℝ) (p : Construction.Pair) (u : Motion.Time) :
    planar (Angle.rotate a p) u = frame a (planar p u) := by
  ext i
  fin_cases i <;> simp [frame,tangent,face,planar_apply,xy_zero,xy_one,
    Angle.rotate,ContinuousLinearMap.rotation_apply,cos_add_pi_div_two,sin_add_pi_div_two]

lemma rotate_walk (a : ℝ) (z : Plane) (t : ℝ) (x y : Plane)
    (p : Construction.Pair) (u : Motion.Time) :
    Sector.walk t (polarFrame a z x) (polarFrame a z y) (Angle.rotate a p) u =
      polarFrame a z (Sector.walk t x y p u) := by
  have he : pin (planar (Angle.rotate a p)) u = frame a (pin (planar p) u) := by
    change planar (Angle.rotate a p) u - u.val • planar (Angle.rotate a p) endpoint =
      frame a (planar p u - u.val • planar p endpoint)
    rw [rotate_path,rotate_path,map_sub,map_smul]
  unfold Sector.walk polarFrame
  rw [he,← map_sub,sub_sub_sub_cancel_right,← map_smul,← map_add,← map_smul,← map_add]
  congr 1
  abel

lemma stays_measurable {δ : ℝ} (hd : δ ∈ Ioo 0 π) (t : ℝ) (x y : Plane) :
    MeasurableSet (Sector.stays δ t x y) := by
  rw [← Sector.union_stays hd t x y]
  exact MeasurableSet.iUnion fun i =>
    ((Kernel.open_survives (Sector.trunc hd i) t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((x,y), p))).measurableSet

theorem rotated_kernel (S : Region) {δ : ℝ} (hd : δ ∈ Ioo 0 π) (a : ℝ) (z : Plane)
    (hs : ∀ x, x ∈ interior S.pts ↔ polarFrame a z x ∈ Sector.cone δ)
    (t : ℝ) (x y : Plane) :
    S.kernel t x y = Sector.kernel δ t (polarFrame a z x) (polarFrame a z y) := by
  have he : S.bridges t x y = Angle.rotate a ⁻¹'
      Sector.stays δ t (polarFrame a z x) (polarFrame a z y) := by
    ext p
    apply forall_congr'
    intro u
    rw [rotate_walk]
    exact hs _
  have hm : MeasurePreserving (Angle.rotate a) standard standard := Angle.rotation_preserving a
  rw [kernel,Sector.kernel,Kernel.gauss,he,hm.measureReal_preimage
    (stays_measurable hd _ _ _).nullMeasurableSet,frame_dist]

variable {p : space 6} {K : Body} (G : Tail.Fan.NormalData K p)

def identify (p : space 6) (i : Fin 6) := polarFrame (theta p i) (displaced p (i+1))

include G in
theorem sector_kernel (i : Fin 6) (t : ℝ) (x y : Plane) :
    (sector (displaced p) i).kernel t x y =
      Sector.kernel (delta p i) t (identify p i x) (identify p i y) :=
  rotated_kernel _ (G.order.gap i) _ _ (sector_shape G i) t x y

include G in
theorem sector_heat (i : Fin 6) {c : Plane} {r t : ℝ} {m : FilterMask}
    (hm : m.InBall c r) (hr : 0 < r) (ht : 0 < t) (v : Ambient) :
    ∀ᵐ x ∂volume, (∫ s, Weierstrass.coeff t s • (sector (displaced p) i).wave m s v) x =
      ∫ y, (Sector.kernel (delta p i) t (identify p i x) (identify p i y) : ℂ) *
        (m.multiplier v) y := by
  filter_upwards [(sector (displaced p) i).heat_identity hm hr ht v] with x hx
  simpa only [sector_kernel G i] using hx

end Polygon.Hexagon.Packet.Spectral.Region
