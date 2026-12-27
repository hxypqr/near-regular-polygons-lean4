import Polygon.OrbitHexWaveSommerfeldEnvelope

/-! Absolute Fubini exchange between physical time and the positive
frequency band, for arbitrary continuous scalar observations. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone

variable {C : Cutoff} (W : Slab)

def piece (C : Cutoff) (h t : ℝ) (F : ℝ → ℂ) (p : ℝ) : ℂ :=
  (C.chi 3 p : ℂ) * ∫ u in (W.test h p t).span, (W.test h p t).φ u * F u

theorem band_integral (hc : Away C) {h : ℝ} (hh : 0 < h) (t : ℝ)
    {F : ℝ → ℂ} (hf : Continuous F) :
    Integrable (piece W C h t F) ∧
    (∫ τ, envelope W hc h t τ * F (t+2*π*h*τ)) =
      (2*π*h)⁻¹ • ∫ p, piece W C h t F p := by
  let S := Ioc W.lo W.hi
  let U (u : ℝ) := W.χ u * F u
  let V (p : ℝ) := (C.chi 3 p : ℂ)
  let d (u p : ℝ) := phase (p/h*(u-t))
  let f (u p : ℝ) := U u * d u p * V p
  have hu : Continuous U := W.smooth.continuous.mul hf
  have hv : Continuous V := (Spectral.test hc).continuous
  have hU : IntegrableOn U S :=
    (hu.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hV : Integrable V := (Spectral.test hc).integrable
  have hi : Integrable (Function.uncurry f) ((volume.restrict S).prod volume) := by
    have h₁ : Continuous (Function.uncurry d) := by unfold Function.uncurry d phase; fun_prop
    refine (hU.mul_prod hV).norm.mono'
      ((((hu.comp continuous_fst).mul h₁).mul (hv.comp continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry,f,d,norm_mul,norm_phase,mul_one,le_refl]
  have he (p : ℝ) : (∫ u in S, f u p) = piece W C h t F p := by
    rw [piece,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    change W.χ u * F u * phase (p/h*(u-t)) * V p =
      V p * (W.χ u * phase (p/h*(u-t)) * F u)
    ring
  have hg := hi.integral_prod_right
  change Integrable (fun p => ∫ u in S, f u p) at hg
  simp_rw [he] at hg
  refine ⟨hg,?_⟩
  rw [rescale W hc hh]
  apply congrArg (fun z : ℂ => (2*π*h)⁻¹ • z)
  calc
    _ = ∫ u in S, ∫ p, f u p := by
      apply integral_congr_ae
      filter_upwards with u
      rw [transform_signal,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with p
      rw [show 2*π*p*((u-t)/(2*π*h)) = p/h*(u-t) by field_simp]
      unfold f U d V
      ring
    _ = ∫ p, ∫ u in S, f u p := integral_integral_swap hi
    _ = _ := by simp_rw [he]

end Polygon.Hexagon.Packet.Spectral.Window

