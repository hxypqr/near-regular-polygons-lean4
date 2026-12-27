import Polygon.OrbitSpatialCoherentFourier

/-! # Exact resolution by translates and frequency modulations in Lebesgue frequency units -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

namespace Profile
variable (G : Profile) (x ξ : Plane) (u v : Ambient)

lemma translated : MemLp (fun z => G.g (z-x)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (G.measurable.comp
    (measurable_id.sub measurable_const)).aestronglyMeasurable).mpr (G.finite.comp_sub_right x)

theorem integral_coeff :
    ∀ᵐ ξ ∂volume, G.coefficients x v ξ = 𝓕 (fun z => G.g (z-x) * v z) ξ := by
  have hi : Integrable (fun z => G.g (z-x) * v z) := (G.translated x).integrable_mul (Lp.memLp v)
  have he := (G.local_mem x v).coeFn_toLp
  filter_upwards [pointwise _ (hi.congr he.symm)] with ξ hξ
  exact hξ.trans (Real.fourier_congr_ae he ξ)

def wave (z : Plane) : ℂ :=
  conj ((Real.fourierChar (-⟪z,ξ⟫_ℝ) : ℂ) * G.g (z-x))

lemma wave_mem : MemLp (G.wave x ξ) 2 volume := by
  have he : Measurable (fun z : Plane => (Real.fourierChar (-⟪z,ξ⟫_ℝ) : ℂ)) :=
    (by fun_prop : Continuous (fun z : Plane => (Real.fourierChar (-⟪z,ξ⟫_ℝ) : ℂ))).measurable
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_star.measurable.comp (he.mul
      (G.measurable.comp (measurable_id.sub measurable_const)))).aestronglyMeasurable).mpr ?_
  simpa [wave,Function.comp_def,norm_mul] using G.finite.comp_sub_right x

def packet : Ambient := (G.wave_mem x ξ).toLp _

lemma pairing :
    ⟪G.packet x ξ,v⟫_ℂ = 𝓕 (fun z => G.g (z-x) * v z) ξ := by
  rw [L2.inner_def,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [(G.wave_mem x ξ).coeFn_toLp] with z hz
  rw [RCLike.inner_apply,packet,hz,wave,starRingEnd_self_apply,Circle.smul_def,smul_eq_mul]
  ring

theorem resolve_packets :
    (∫ x : Plane, ∫ ξ : Plane, ⟪⟪G.packet x ξ,u⟫_ℂ,⟪G.packet x ξ,v⟫_ℂ⟫_ℂ) = ⟪u,v⟫_ℂ := by
  refine Eq.trans ?_ (G.resolution u v)
  apply integral_congr_ae
  filter_upwards with x
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [G.integral_coeff x u,G.integral_coeff x v] with ξ hu hv
  rw [hu,hv,G.pairing,G.pairing]

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
