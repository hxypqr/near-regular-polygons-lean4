import Polygon.OrbitWordParamConeWindowMeas
import Polygon.OrbitWordParamConeMotionGate

/-! # Measurability in the real developed integration variables -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors
namespace Slab
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) (W : Fin (m+1) → Local)
variable {K : Body} {z : space n}

lemma unroll_iso (z : space n) (v : List (Fin n)) : Isometry (unfoldPoint z v) :=
  Isometry.of_dist_eq fun x y => by rw [unfoldPoint_dist,unfoldPoint_cancel]

lemma sites_cont (z : space n) (s : Arms m) (i : Fin (m+1)) :
    Continuous (fun x => sites D z s x i) := by
  have hc := (cuts_smooth s i).continuous
  have hh := (heights_smooth (m:=m) i).continuous
  unfold sites samplingPoint sampleOffset
  fun_prop

lemma center_cont (z : space n) (i : Fin n) : Continuous (centerFrame z i) :=
  (frame (Tail.Fan.theta z i)).continuous.comp (continuous_id.sub continuous_const)

lemma sites_physical_meas (H : Tail.Fan.NormalData K z)
    (s T : Arms m) (p h : ℝ) :
    Measurable (fun x => atSites D W z (sites D z s x) (frequency p x) T h) := by
  have hu (i) : Continuous (fun x => entry D z (sites D z s x) i) :=
    (center_cont z _).comp ((unroll_iso z _).continuous.comp (sites_cont D z s (i-1)))
  have hv (i) : Continuous (fun x => exitPoint D z (sites D z s x) i) :=
    (center_cont z _).comp (sites_cont D z s i)
  unfold atSites scaled physical
  refine measurable_const.mul (measurable_const.mul (Finset.measurable_prod _ ?_))
  intro i _
  exact (W i).W.physical_meas (H.gap _) (hu i).measurable (hv i).measurable
    (freq_smooth p i).continuous.measurable h (T i)

lemma sitePulse_meas (z : space n) (s T : Arms m) (p h : ℝ) (G : Gates m)
    (i : Fin (m+1)) (e : Bool) :
    Measurable (fun x => sitePulse D z G T h (frequency p x) (sites D z s x) i e) := by
  have hu : Measurable (fun x => source D z (sites D z s x) i) :=
    (((unroll_iso z _).continuous.comp (sites_cont D z s (i-1))).sub continuous_const).measurable
  have hv : Measurable (fun x => target D z (sites D z s x) i) :=
    ((sites_cont D z s i).sub continuous_const).measurable
  let u := movedSide (D.legs i).start z
  have ha {f : V m → Plane} (hf : Measurable f) :
      Measurable (fun x => InnerProductGeometry.angle u (f x)) := by
    unfold InnerProductGeometry.angle
    exact continuous_arccos.measurable.comp (by fun_prop)
  have hd : Measurable (fun x => directions D z (sites D z s x) i e) := by
    cases e
    · exact measurable_const.prodMk ((ha hu).sub (ha hv))
    exact measurable_const.prodMk ((ha hu).add (ha hv))
  have hf := (freq_smooth p i).continuous.measurable
  have hg := (G i e).moving_meas hd hv.norm hu.norm hf h
  have hs : Measurable (fun x => (√(‖target D z (sites D z s x) i‖ *
      ‖source D z (sites D z s x) i‖))⁻¹) := by fun_prop
  have hm : Measurable (fun x => (↑(2*π*h):ℂ)⁻¹ * phase (frequency p x i/h *
      (‖source D z (sites D z s x) i‖ + ‖target D z (sites D z s x) i‖ - T i))) := by
    unfold phase
    fun_prop
  exact hm.mul (hs.smul hg)

lemma sites_model_meas (z : space n) (s T : Arms m) (p h : ℝ) (G : Gates m) :
    Measurable (fun x => mix D (sitePulse D z G T h (frequency p x) (sites D z s x))) := by
  simp_rw [mix_factors]
  refine measurable_const.mul (Finset.measurable_prod _ ?_)
  exact fun i _ => (sitePulse_meas D z s T p h G i false).sub
    (sitePulse_meas D z s T p h G i true)

end Slab


end Polygon.Transfer.NormalForm.Cone
