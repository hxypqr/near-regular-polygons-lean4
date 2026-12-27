import Polygon.OrbitHexWaveMass

/-! # Local Fourier analysis in the physical plane with a normalized translated window -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

structure Profile where
  g : Plane → ℂ
  measurable : Measurable g
  bounded : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M
  finite : Integrable (fun z => ‖g z‖^2)
  mass : (∫ z, ‖g z‖^2) = 1

namespace Profile
variable (G : Profile) (x : Plane) (u v : Ambient)

theorem local_mem : MemLp (fun z => G.g (z-x) * v z) 2 volume := by
  obtain ⟨M,hm⟩ := G.bounded
  apply MemLp.of_le_mul (c:=M) (Lp.memLp v)
    (((G.measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable v))
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)

def coefficients : Ambient := 𝓕 ((G.local_mem x v).toLp _)

def kernel (x z : Plane) := ‖G.g (z-x)‖^2 • ⟪u z,v z⟫_ℂ

theorem local_inner : ⟪G.coefficients x u,G.coefficients x v⟫_ℂ = ∫ z, G.kernel u v x z := by
  rw [coefficients,coefficients,Lp.inner_fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(G.local_mem x u).coeFn_toLp,(G.local_mem x v).coeFn_toLp] with z hu hv
  rw [hu,hv,kernel,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.real_smul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

set_option maxHeartbeats 600000 in
theorem kernel_integrable :
    Integrable (Function.uncurry (G.kernel u v)) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (G.kernel u v)) :=
    ((G.measurable.comp (measurable_snd.sub measurable_fst)).norm.pow_const 2).smul
      (((Lp.stronglyMeasurable u).measurable.comp measurable_snd).inner
       ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun z => ?_
    change Integrable (fun x => ‖G.g (z-x)‖^2 • ⟪u z,v z⟫_ℂ) volume
    exact (G.finite.comp_sub_left z).smul_const ⟪u z,v z⟫_ℂ
  simp only [Function.uncurry,kernel,norm_smul,norm_pow,norm_norm,
    integral_mul_const,integral_sub_left_eq_self (fun x => ‖G.g x‖^2) volume,G.mass,one_mul]
  exact (L2.integrable_inner (𝕜:=ℂ) u v).norm

theorem resolution : (∫ x, ⟪G.coefficients x u,G.coefficients x v⟫_ℂ) = ⟪u,v⟫_ℂ := by
  simp_rw [local_inner]
  rw [integral_integral_swap (G.kernel_integrable u v),L2.inner_def]
  simp only [kernel,integral_smul_const,integral_sub_left_eq_self (fun x => ‖G.g x‖^2) volume,
    G.mass,one_smul]

end Profile
end Polygon.Transfer.NormalForm.Sectors.Coherent
