import Polygon.OrbitSpatialRadialPass
import Polygon.OrbitWordParamConeLineTimes
import Polygon.OrbitHexWaveSommerfeldRadialTick

/-! # A radial test with spatial mask, Jacobian and independent observation times -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice Hexagon.Packet CornerRate
open scoped ContDiff


variable {z : Marked} {d : ℝ}

def rayMask (hd : 0 < d) (f : Plane → ℂ) (w : Marked) (t : ℝ) :=
  tickWeight hd t * f (point w.2.1 w.2.2 (tick d t))

lemma mask_regular (hd : 0 < d) {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (S : Set Marked) :
    Cone.Slab.Slice.Regular S (rayMask hd f) := by
  intro w _
  have ht := tickWeight_smooth hd
  change ContDiffAt ℝ ∞ (fun z : Marked × ℝ => tickWeight hd z.2 *
    f (point z.1.2.1 z.1.2.2 (tick d z.2))) w
  unfold point tick
  fun_prop

lemma mask_flat (hd : 0 < d) (f : Plane → ℂ) (w : Marked) (t : ℝ)
    (ht : t ∈ ({0,1} : Set ℝ)) : rayMask hd f w =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [tickWeight_flat hd t ht] with u hu
  rw [rayMask,hu,zero_mul]

def rayIntegral (W V : Slab) (hd : 0 < d) (f : Plane → ℂ) (T T' h : ℝ) (w : Marked) :=
  ∫ t in (0:ℝ)..1, rayMask hd f w t * W.planar (rayLeg fstLeg d w t) h (pMark w) T *
    V.planar (rayLeg sndLeg d w t) h (qMark w) T'

lemma ray_times (W V : Slab) (hd : 0 < d) (f : Plane → ℂ) (T T' h : ℝ) (w : Marked) :
    ‖rayIntegral W V hd f T T' h w‖ =
    ‖pass W V (rayLeg fstLeg d) (rayLeg sndLeg d) pMark qMark (rayMask hd f) 0 h w‖ := by
  have he (t : ℝ) :
      rayMask hd f w t * W.planar (rayLeg fstLeg d w t) h (pMark w) T *
        V.planar (rayLeg sndLeg d w t) h (qMark w) T' =
      (phase (pMark w/h*(0-T))*phase (qMark w/h*(0-T'))) *
        (rayMask hd f w t * W.planar (rayLeg fstLeg d w t) h (pMark w) 0 *
          V.planar (rayLeg sndLeg d w t) h (qMark w) 0) := by
    rw [W.planar_time _ _ _ 0 T,V.planar_time _ _ _ 0 T']
    ring
  unfold rayIntegral Cone.Slab.Slice.pass
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,norm_mul,norm_mul,norm_phase,norm_phase,
    one_mul,one_mul]

theorem ray_decay (hz : Transverse z.1 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, ∀ hd : 0 < d, d ≤ ε →
      ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ w ∈ closedBall z ε,
      ∀ T T' : ℝ, ‖rayIntegral W V hd f T T' h w‖ ≤ C*h^k := by
  obtain ⟨ε,hε,he⟩ := ray_pass (z:=z) hz
  refine ⟨ε,hε,fun d hd hl W V f hf k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he d ⟨hd,hl⟩ W V _ (mask_regular hd hf _)
    (fun w _ => mask_flat hd f w) 0 k
  refine ⟨C,hC,fun h hh w hw T T' => ?_⟩
  rw [ray_times]
  exact hc h hh w hw

end Polygon.Transfer.NormalForm.Sectors.Radial
