import Polygon.OrbitSectorControl

/-! # Time derivative of the Gaussian packet -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set

def speed (ν β t : ℝ) (x : Plane) := pulse ν β t x *
  (4*(β/(1+4*β*t))^2 * ‖x‖^2 - 4*(β/(1+4*β*t))*(ν+1))

variable {ν β t : ℝ} {x : Plane}

set_option maxHeartbeats 600000 in
lemma pulse_time (ν : ℝ) (hβ : 0 < β) (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun r => pulse ν β r x) (speed ν β t x) t := by
  have hp : 0 < 1+4*β*t := by positivity
  have hq : 0 < 1/(1+4*β*t) := by positivity
  have hu : HasDerivAt (fun s => 1+4*β*s) (4*β) t := by
    simpa using ((hasDerivAt_id' t).const_mul (4*β)).const_add 1
  have hv := ((hasDerivAt_const t (1:ℝ)).div hu hp.ne').rpow_const (p:=ν+1) (Or.inl hq.ne')
  have hw := ((hasDerivAt_const t (-(β*‖x‖^2))).div hu hp.ne').exp
  convert! (hv.const_mul (sqrt 2 * sin (ν*azimuth x) * ‖x‖^ν)).mul hw using 1
  simp only [speed,pulse,Pi.div_apply,Real.rpow_sub_one hq.ne']
  field_simp
  ring

lemma speed_cont (hν : 1 ≤ ν) (hβ : 0 < β) (ht : t ∈ Icc (0:ℝ) 1) (x : Plane) :
    ContinuousAt (Function.uncurry (speed ν β)) (t,x) := by
  have hp : 0 < 1+4*β*t := by have := ht.1; positivity
  have hc : ContinuousAt (fun q : ℝ × Plane => β/(1+4*β*q.1)) (t,x) :=
    continuousAt_const.div (by fun_prop) hp.ne'
  apply ((pulse_envelope hν hβ).cont t ht x).mul
  exact ((continuousAt_const.mul (hc.pow 2)).mul
    (continuous_snd.norm.continuousAt.pow 2)).sub
      ((continuousAt_const.mul hc).mul continuousAt_const)

end CornerRate.Sector
end Polygon
