import Polygon.OrbitHexWaveRegionHeat
import Polygon.OrbitSectorEvents
import Polygon.OrbitAngleRotation

/-! An exact one-wall image formula for the half-plane kernel at
arbitrary positive time and arbitrary interior endpoints. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Set CornerRate CornerRate.Construction
open Hinge.Tent Hinge.Tent.FourBridge Tangential
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {S : Region} {θ b a : ℝ} {x y : Plane}

lemma normal_pin (θ : ℝ) (p : Construction.Pair) (hp : planar p start = 0) (u : Time) :
    face θ (pin (planar p) u) = scalarLoop (Angle.rotate θ p).1 u := by
  have h₀ : p.1 start = 0 := by simpa [planar_apply,xy_zero] using congrArg (fun z => z 0) hp
  have h₁ : p.2 start = 0 := by simpa [planar_apply,xy_one] using congrArg (fun z => z 1) hp
  simp [face,pin,scalarLoop_apply,Angle.rotate,ContinuousLinearMap.rotation_apply,h₀,h₁,
    planar_apply,xy_zero,xy_one,show endpoint = finish from rfl]

theorem wall_law (hs : interior S.pts = {z | face θ z < b}) (ha : 0 < a)
    (hx : face θ x < b) (hy : face θ y < b) :
    standard.real (S.bridges a x y) =
      1 - exp (-((b-face θ x)*(b-face θ y))/a) := by
  haveI := standardReal_spec.gaussian
  let F := fun p : Construction.Pair => scalarLoop (Angle.rotate θ p).1
  have hf : MeasurePreserving F standard Scalar.loops :=
    (Scalar.loops_law.comp (show MeasurePreserving Prod.fst standard standardReal from
      measurePreserving_fst)).comp (Angle.rotation_preserving θ)
  let A := Scalar.bare (2*a) (b-face θ x) (b-face θ y)
  have hm : MeasurableSet A := by
    unfold A
    rw [Scalar.bare_eq _ _ _ (fun _ => univ)]
    exact Scalar.measurable_events _ _ _ _ (fun _ => MeasurableSet.univ)
  have he : (S.bridges a x y) =ᵐ[standard] (F ⁻¹' A) := by
    filter_upwards [(standardBrownian Kernel.heat_diagonal).wiener.start] with p hp
    apply propext
    apply forall_congr'
    intro u
    rw [hs]
    change face θ (x + u.val • (y-x) + √(2*a) • pin (planar p) u) < b ↔
      0 < (1-u.val)*(b-face θ x) + u.val*(b-face θ y) -
        √(2*a)*scalarLoop (Angle.rotate θ p).1 u
    rw [map_add,map_add,map_smul,map_sub,map_smul,normal_pin _ _ hp,smul_eq_mul,smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [measureReal_congr he,hf.measureReal_preimage hm.nullMeasurableSet]
  unfold A
  rw [Scalar.measure_bare (by positivity) (sub_pos.mpr hx) (sub_pos.mpr hy)]
  congr 2
  field_simp

theorem wall_kernel (hs : interior S.pts = {z | face θ z < b}) (ha : 0 < a)
    (hx : face θ x < b) (hy : face θ y < b) :
    S.kernel a x y = Kernel.gauss a x y *
      (1 - exp (-((b-face θ x)*(b-face θ y))/a)) := by
  rw [kernel,wall_law hs ha hx hy]
  rfl

end Polygon.Hexagon.Packet.Spectral.Region
