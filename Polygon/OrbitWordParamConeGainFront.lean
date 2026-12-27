import Polygon.OrbitWordParamConeGainIntegral
import Polygon.OrbitWordParamConeRadialRay
import Polygon.OrbitHexWaveSommerfeldStrictWeight

/-! # Exact frequency average of the diffracted front and its uniform size -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Spectral
variable (W : Slab) {C : Cutoff} {D : ℝ}

open Angle.Sommerfeld Sector.Radial

lemma freq_exchange (hc : Away C) (hw : w ∈ Ioc (0:ℝ) π) (ψ r s h T : ℝ) :
    let K := fun u p => (C.chi 3 p : ℂ) * (√h : ℂ) * W.planar (length r s u) h p T
    Integrable (fun p => ∫ u in Ioi (0:ℝ), (Sector.Radial.weight w ψ u : ℂ) * K u p) ∧
      (∫ p, ∫ u in Ioi (0:ℝ), (Sector.Radial.weight w ψ u : ℂ) * K u p) =
        ∫ u in Ioi (0:ℝ), (Sector.Radial.weight w ψ u : ℂ) * W.testedPlane C (length r s u) h T := by
  intro K
  obtain ⟨M,hM,he⟩ := W.planar_cost
  let g := fun p => |C.chi 3 p| * √h * (M * (1+|p/h|))
  have hm : Measurable (Function.uncurry K) :=
    ((Complex.continuous_ofReal.measurable.comp
      ((smooth_chi hc).continuous.measurable.comp measurable_snd)).mul_const _).mul
        (W.planar_meas ((length_cont r s).measurable.comp measurable_fst) measurable_snd h T)
  have hg : Integrable g := by
    have hf : HasCompactSupport (C.chi 3) := C.band.compact.mul_right
    have hg' : Continuous g := by
      have := (smooth_chi hc).continuous
      unfold g
      fun_prop
    exact hg'.integrable_of_hasCompactSupport hf.abs.mul_right.mul_right
  have hb (u p : ℝ) : ‖K u p‖ ≤ g p := by
    unfold K g
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (he _ (length_nonneg _ _ _) _ _ _) (by positivity)

  have hi (u : ℝ) : Integrable (K u) :=
    hg.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hb u))
  have hj (u : ℝ) : (∫ p, ‖K u p‖) ≤ ∫ p, g p :=
    integral_mono (hi u).norm hg (hb u)
  have hw' : Measurable (fun u => (Sector.Radial.weight w ψ u : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (weight_meas _ _)
  obtain ⟨hi',-,he'⟩ := Sector.exchange hw' (mass hw ψ).1.ofReal hm (Eventually.of_forall hi) hj
  exact ⟨hi',he'⟩

def testedFront (C : Cutoff) (w ψ r s h T : ℝ) :=
  ∫ p, (C.chi 3 p : ℂ) * (√h : ℂ) * (W.test h p T).action (diffractiveWave w ψ r s)

lemma testedFront_eq (hc : Away C) (hw : w ∈ Ioc (0:ℝ) π) (hr : 0 < r) (hs : 0 < s)
    (ψ h T : ℝ) :
    Integrable (fun p => (C.chi 3 p : ℂ) * (√h : ℂ) *
      (W.test h p T).action (diffractiveWave w ψ r s)) ∧
    W.testedFront C w ψ r s h T =
      ∫ u in Ioi (0:ℝ), (Sector.Radial.weight w ψ u : ℂ) * W.testedPlane C (length r s u) h T := by
  unfold testedFront
  simp_rw [action_diffractive _ hr hs hw,← integral_const_mul]
  simp_rw [mul_left_comm ((C.chi 3 _ : ℂ) * (√h : ℂ)) (Sector.Radial.weight w ψ _ : ℂ)]
  exact W.freq_exchange hc hw ψ r s h T

theorem testedFront_gain (hc : Away C) (ha : 0 < a) {u : Angle} (hu : Legal u) :
    ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧
      ∀ θ ∈ Metric.closedBall u d, θ.1 ∈ Ioc (0:ℝ) π →
        ∀ r ≥ a, ∀ s ≥ a, ∀ h ∈ Ioc (0:ℝ) 1, ∀ T : ℝ,
        ‖W.testedFront C θ.1 θ.2 r s h T‖ ≤ B*√h := by
  obtain ⟨d,N,hd,hN,hb⟩ := hu.density_control
  obtain ⟨M,hM,hm⟩ := W.testedPlane_gain hc ha
  refine ⟨d,N*M,hd,by positivity,fun θ hθ hw r hr s hs h hh T => ?_⟩
  rw [(W.testedFront_eq hc hw (ha.trans_le hr) (ha.trans_le hs) θ.2 h T).2]
  refine (norm_integral_le_integral_norm _).trans (hm h hh r hr s hs T
    (fun t => (Sector.Radial.weight θ.1 θ.2 t : ℂ)) N hN
    (Complex.continuous_ofReal.measurable.comp (weight_meas _ _)) ?_).2
  intro t _
  simpa only [Complex.norm_real,Real.norm_eq_abs] using (hb θ hθ t).2


/-- After undoing the symbol normalization the diffraction contribution is
bounded, whereas the direct images can be of order 1/√h. -/
theorem diffractive_bound (hc : Away C) (ha : 0 < a) {u : Angle} (hu : Legal u) :
    ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧
      ∀ θ ∈ Metric.closedBall u d, θ.1 ∈ Ioc (0:ℝ) π →
        ∀ r ≥ a, ∀ s ≥ a, ∀ h ∈ Ioc (0:ℝ) 1, ∀ T : ℝ,
        ‖∫ p, (C.chi 3 p : ℂ) * (W.test h p T).action
          (diffractiveWave θ.1 θ.2 r s)‖ ≤ B := by
  obtain ⟨d,B,hd,hB,hb⟩ := W.testedFront_gain hc ha hu
  refine ⟨d,B,hd,hB,fun θ hθ hw r hr s hs h hh T => ?_⟩
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hh.1)
  refine le_trans (le_of_eq ?_) (hb θ hθ hw r hr s hs h hh T)
  unfold testedFront
  conv_lhs => rw [← Complex.norm_of_nonneg (sqrt_nonneg h),← norm_mul,← integral_mul_const]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun p => mul_right_comm _ _ _)

end Slab


end Polygon.Transfer.NormalForm.Cone
