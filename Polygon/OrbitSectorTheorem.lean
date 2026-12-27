import Polygon.OrbitSectorRays
import Polygon.OrbitSectorLaplacian
import Polygon.OrbitSectorLocalMean
import Polygon.OrbitSectorSpeed
import Polygon.OrbitSectorComparison

/-! # Cartesian differential equation of the Gaussian packet in the cone -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Tangential Construction Phase
open scoped ContDiff

variable {δ ν β t : ℝ} {x : Plane}

lemma negative_side (hx : x ∈ cone δ) : x 0 < 0 := by
  simpa [face] using (show face 0 x < 0 from hx.1)

lemma theta_eq (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) :
    azimuth x = π/2 - arctan (x 1 / x 0) := by
  obtain ⟨p,hp,rfl⟩ := point_onto hd hx
  have ha := hp.1.1
  have hb : p.1 < π := hp.1.2.trans (sub_lt_self _ hd.1)
  have hu : 0 < p.2 := hp.2
  have hv := sqrt_pos_of_pos hu
  rw [point_azimuth ⟨ha.le,hb.le⟩ hu,point,xy_one,xy_zero,neg_div_neg_eq,
    mul_div_mul_left _ _ hv.ne']
  have he : cos p.1 / sin p.1 = tan (π/2-p.1) := by
    rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
  rw [he,arctan_tan (by linarith) (by linarith)]
  ring

lemma Q_norm (x : Plane) : Q x = ‖x‖^2 := by
  rw [Q,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [sq]

lemma pulse_mode (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) (ν β t : ℝ) :
    pulse ν β t x = mode ν (β/(1+4*β*t)) (sqrt 2 * (1/(1+4*β*t))^(ν+1)) x := by
  have hx' := negative_side hx
  have hn : x ≠ 0 := fun h => hx'.ne (by rw [h]; rfl)
  have hp := norm_pos_iff.mpr hn
  rw [pulse,theta_eq hd hx,mode,A,B,Q_norm,log_pow,rpow_def_of_pos hp,
    show ν/2 * (((2:ℕ):ℝ) * log ‖x‖) = log ‖x‖ * ν by push_cast;ring,
    sub_eq_add_neg (log ‖x‖ * ν),exp_add,div_mul_eq_mul_div β (1+4*β*t),neg_div]
  ring

lemma pulse_local (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) (ν β t : ℝ) :
    pulse ν β t =ᶠ[𝓝 x] mode ν (β/(1+4*β*t)) (sqrt 2 * (1/(1+4*β*t))^(ν+1)) := by
  filter_upwards [(cone_open δ).mem_nhds hx] with y hy using pulse_mode hd hy ν β t

lemma pulse_smooth (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) (ν β t : ℝ) :
    ContDiffAt ℝ ∞ (pulse ν β t) x :=
  (mode_smooth (negative_side hx) _ _ _).congr_of_eventuallyEq (pulse_local hd hx ν β t)

lemma pulse_lap (hd : δ ∈ Ioo 0 π) (hx : x ∈ cone δ) (ν β t : ℝ) :
    Strict.lap (pulse ν β t) x = speed ν β t x := by
  rw [lap_congr (pulse_local hd hx ν β t),mode_lap (negative_side hx),Q_norm,speed,
    pulse_mode hd hx]

theorem packet_caloric (hd : δ ∈ Ioo 0 π) (n : ℕ) (hβ : 0 < β) :
    Caloric δ (pulse (Angle.order (Angles.ratio δ) n) β) := by
  have hν := Angle.order_one (Angle.ratio_one hd) n
  have he := pulse_envelope hν hβ
  refine ⟨he,fun _ _ _ hx => pulse_wall hd n hx,pulse_decay hν hβ,?_⟩
  intro s hs z hz
  apply local_mean he (fun _ ht => pulse_time _ hβ ht) hs
    (speed_cont hν hβ (Ioc_subset_Icc_self hs) z) _ (pulse_lap hd hz _ _ _)
  filter_upwards [(cone_open δ).mem_nhds hz] with y hy using pulse_smooth hd hy _ _ _

theorem propagation : Propagation := by
  intro δ hd n k
  have h := packet_caloric hd n (by positivity : 0 < (k:ℝ)+1)
  dsimp only
  intro x hx
  simpa only [pulse_zero] using
    h.solution hd (by norm_num : (1:ℝ)/2 ∈ Ioc (0:ℝ) 1) hx

theorem classical_polygon : ClassicalPolygon := propagation.classical

end CornerRate.Sector
end Polygon
