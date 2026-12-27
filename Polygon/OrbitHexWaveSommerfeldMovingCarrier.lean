import Polygon.OrbitHexWaveSommerfeldMovingTail

/-! Physical coherent states with Schwartz profiles and their L² representatives. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


def carrier (h : ℝ) (ξ : Plane) := (2*π*h)⁻¹ • ξ

def relative (h : ℝ) (ξ ζ : Plane) := √h • (ζ - carrier h ξ)

def state (g : Plane → ℂ) (h : ℝ) (x ξ z : Plane) : ℂ :=
  phase (2*π*⟪z,carrier h ξ⟫_ℝ) * ↑((√h)⁻¹) * g ((√h)⁻¹ • (z-x))

variable (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ : Plane)

lemma state_continuous : Continuous (state g h x ξ) := by
  unfold state
  exact ((phase_smooth.continuous.comp (by fun_prop)).mul continuous_const).mul
    (g.continuous.comp (by fun_prop))

include hh in
lemma state_integrable : Integrable (state g h x ξ) := by
  have hg := ((integrable_comp_smul_iff volume (⇑g)
    (inv_ne_zero (Real.sqrt_pos.mpr hh).ne')).mpr g.integrable).comp_sub_right x
  apply (hg.const_mul (↑((√h)⁻¹) : ℂ)).mono
    (state_continuous g x ξ).aestronglyMeasurable
  filter_upwards with z
  simp only [state,norm_mul,norm_phase,one_mul,le_refl]

include hh in
lemma state_mem : MemLp (state g h x ξ) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (state_continuous g x ξ).aestronglyMeasurable).mpr
  simp only [state,norm_mul,norm_phase,one_mul,mul_pow]
  exact (((integrable_comp_smul_iff volume (fun z => ‖g z‖^2)
    (inv_ne_zero (Real.sqrt_pos.mpr hh).ne')).mpr
    ((memLp_two_iff_integrable_sq_norm (g.memLp 2 volume).1).mp (g.memLp 2 volume))).comp_sub_right x).const_mul _

def packet (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ : Plane) : Ambient :=
  (state_mem g hh x ξ).toLp _

lemma packet_ae : ⇑(packet g hh x ξ) =ᵐ[volume] state g h x ξ :=
  (state_mem g hh x ξ).coeFn_toLp

theorem packet_scaled (G : Profile) (hg : ∀ z, g z = conj (G.g z)) :
    packet g hh x ξ = (G.dilate hh).scaled h x ξ := by
  apply Lp.ext
  filter_upwards [packet_ae g hh x ξ,
    ((G.dilate hh).wave_mem x (carrier h ξ)).coeFn_toLp] with z hz hw
  rw [hz]
  refine Eq.trans ?_ hw.symm
  simp only [state,hg,Profile.wave,Profile.dilate,Real.fourierChar_apply,
    map_mul,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I,phase]
  push_cast
  ring_nf

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

