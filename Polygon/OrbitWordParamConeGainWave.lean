import Polygon.OrbitWordParamConeGainTail
import Polygon.OrbitRoutePromptCauchy

/-! # Polynomially weighted strict time-decay estimates for the physical aperture -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {V : Bool → Set Rays}

lemma StrictBand.integrable (H : StrictBand T d U) (hw : T-d < W.lo) (hc : Away C)
    {z : Rays} (hz : z ∈ U) (hh : 0 < h) (t : ℝ) :
    Integrable (fun p => (C.chi 3 p:ℂ) * W.lagged z h p t) := by
  obtain ⟨_,_,_,_,_,he⟩ := H.transformed hw hc 0
  exact (he z hz h hh t).1

lemma strict_wave_eq (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo) (hc : Away C)
    {δ : ℝ} (hd : δ ∈ Ioo (0:ℝ) π) {x y : Plane} (hx : x ∈ Sector.cone δ)
    (hy : y ∈ Sector.cone δ) (hv : ∀ b, physicalRays δ x y b ∈ V b)
    (hh : 0 < h) (t : ℝ) :
    Region.waveKernel W C h t δ id x y = (2*π*h)⁻¹ •
      (W.rayBand C (physicalRays δ x y false) h t -
        W.rayBand C (physicalRays δ x y true) h t) := by
  simp only [Region.waveKernel,Region.waveDensity,id_eq,Sector.Test.weak_pair_split _ hd hx hy,
    mul_sub,rayBand]
  exact congrArg (fun c : ℂ => (2*π*h)⁻¹ • c)
    (integral_sub ((H false).integrable hw hc (hv false) hh t)
      ((H true).integrable hw hc (hv true) hh t))

theorem strict_wave_decay (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo) (hc : Away C)
    (j : ℕ) (L : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ x y : Plane,
      (∀ b, physicalRays δ x y b ∈ V b) → ∀ h ∈ Ioc (0:ℝ) 1, ∀ t : ℝ, |t| ≤ L →
      h * (1+|(‖x‖+‖y‖-t)/h|^j) * ‖Region.waveKernel W C h t δ id x y‖ ≤ R := by
  obtain ⟨A,hA,ha⟩ := (H false).time_decay hw hc j L
  obtain ⟨B,hB,hb⟩ := (H true).time_decay hw hc j L
  refine ⟨(A+B+1)/(2*π),by positivity,fun δ hd x y hv h hh t ht => ?_⟩
  have h₀ := hh.1

  by_cases hs : x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ
  · rw [strict_wave_eq H hw hc hd hs.1 hs.2 hv h₀ t,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2*π*h)⁻¹)]
    let D := 1+|(‖x‖+‖y‖-t)/h|^j
    have hD : 0 ≤ D := by unfold D; positivity
    have he (v : ℝ) : h*D*((2*π*h)⁻¹*v) = D*v/(2*π) := by field_simp
    rw [he]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hD).trans ?_
    rw [mul_add]
    exact (add_le_add (ha _ (hv false) h hh t ht) (hb _ (hv true) h hh t ht)).trans
      (le_add_of_nonneg_right zero_le_one)
  simp only [Region.waveKernel,Region.waveDensity,id_eq,Sector.Test.weakKernel,
    Sector.Test.field,Sector.retardedPair,if_neg hs,
    Complex.ofReal_zero,mul_zero,integral_zero,smul_zero,norm_zero]
  positivity

end Polygon.Transfer.NormalForm.Cone.Slab
