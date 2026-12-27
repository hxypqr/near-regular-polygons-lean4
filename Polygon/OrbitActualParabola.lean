import Polygon.OrbitWordParamFresnel
import Polygon.OrbitWordParamConeEulerBand

/-! The Fourier transform of a measure on a parabola is smooth when
the measure has moments of every order. The first coordinate is a parameter. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Planar
open Real Filter Topology MeasureTheory Set Hexagon.Packet FourierTransform
open scoped ContDiff SchwartzMap InnerProductSpace FourierTransform
variable {D t s : ℝ}

def graph (ξ : Plane) := (ξ,(ξ 1)^2)

lemma graph_cont : Continuous graph := by unfold graph; fun_prop

def form : (Plane × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  - ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).smulRight
        (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (π • ContinuousLinearMap.snd ℝ ℝ ℝ)

def transfer (a : 𝓢(Plane,ℂ)) (v : ℝ × ℝ) :=
  ∫ ξ : Plane, phase (2*π*(ξ 0*v.1 - π*(ξ 1)^2*v.2)) * (𝓕 a) ξ

lemma graph_moment (a : 𝓢(Plane,ℂ)) (n : ℕ) :
    Integrable (fun v : Plane × ℝ => ‖v‖^n * ‖a v.1‖) (volume.map graph) := by
  have hc : Continuous (fun v : Plane × ℝ => ‖v‖^n * ‖a v.1‖) := by fun_prop
  rw [integrable_map_measure hc.aestronglyMeasurable graph_cont.aemeasurable]
  refine ((a.integrable_pow_mul volume n).add (a.integrable_pow_mul volume (2*n))).mono'
    (hc.comp graph_cont).aestronglyMeasurable ?_
  filter_upwards with ξ
  have hv : ‖(ξ 1)^2‖ ≤ ‖ξ‖^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ξ 1) _
  change ‖‖graph ξ‖^n * ‖a ξ‖‖ ≤ ‖ξ‖^n * ‖a ξ‖ + ‖ξ‖^(2*n) * ‖a ξ‖
  rw [Real.norm_of_nonneg (by positivity),←add_mul,pow_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [graph,Prod.norm_def]
  rcases max_choice ‖ξ‖ ‖ξ 1 ^ 2‖ with he | he
  · rw [he]
    exact le_add_of_nonneg_right (by positivity)
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) hv n).trans (le_add_of_nonneg_left (by positivity))

theorem transfer_smooth (a : 𝓢(Plane,ℂ)) : ContDiff ℝ ∞ (transfer a) := by
  have hs := VectorFourier.contDiff_fourierIntegral form (f:=fun v : Plane × ℝ => (𝓕 a) v.1)
    (N:=⊤) (μ:=volume.map graph) (fun j _ => graph_moment (𝓕 a) j)
  convert! hs using 1
  funext v
  rw [VectorFourier.fourierIntegral,integral_map graph_cont.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with ξ
    rw [Circle.smul_def,Real.fourierChar_apply]
    have he : form.toLinearMap₁₂ (graph ξ) v = -(ξ 0 * v.1) + (ξ 1)^2*(π*v.2) := rfl
    rw [he]
    have he' : -(-(ξ 0 * v.1) + (ξ 1)^2*(π*v.2)) = ξ 0*v.1 - π*(ξ 1)^2*v.2 := by ring
    rw [he']
    rfl
  apply Continuous.aestronglyMeasurable
  change Continuous (fun x : Plane × ℝ => Real.fourierChar (-(form x) v) • (𝓕 a) x.1)
  fun_prop

lemma synthesis (a : 𝓢(Plane,ℂ)) (D s : ℝ) :
    a !₂[D,s] = ∫ ξ : Plane, phase (2*π*(ξ 0*D + ξ 1*s)) * (𝓕 a) ξ := by
  have hx : (𝓕⁻ (𝓕 a)) !₂[D,s] = a !₂[D,s] := by rw [fourierInv_fourier_eq]
  rw [←hx,SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  have he : ⟪ξ,(!₂[D,s] : Plane)⟫_ℝ = ξ 0*D + ξ 1*s := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [RCLike.inner_apply,mul_comm]
  rw [he]
  rfl

lemma transfer_zero (a : 𝓢(Plane,ℂ)) (D : ℝ) :
    transfer a (D,0) = a !₂[D,0] := by
  rw [synthesis]
  simp [transfer]

end Polygon.Transfer.NormalForm.Cone.Planar
