import Polygon.OrbitSpatialForcingMobile

/-! # Continuous linear synthesis of a single moving packet
The square-root scale cancels exactly against the planar Jacobian,
uniformly in position, momentum and positive time. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology MeasureTheory
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped SchwartzMap

variable {h : ℝ} (hh : 0 < h) (x ξ : Plane)

theorem packet_norm (g : 𝓢(Plane,ℂ)) :
    ‖packet g hh x ξ‖ = ‖g.toLp 2 volume‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ambient_norm,ambient_norm]
  calc
    _ = ∫ z, ((√h)⁻¹)^2 * ‖g ((√h)⁻¹ • (z-x))‖^2 := by
      apply integral_congr_ae
      filter_upwards [packet_ae g hh x ξ] with z he
      simp only [he,state,norm_mul,norm_phase,one_mul,Complex.norm_real,
        Real.norm_eq_abs,mul_pow,sq_abs]
    _ = ∫ z, ‖g z‖^2 := by
      rw [integral_const_mul,integral_sub_right_eq_self (fun z => ‖g ((√h)⁻¹ • z)‖^2) x,
        Measure.integral_comp_smul_of_nonneg volume (fun z => ‖g z‖^2) _ (hR:=by positivity)]
      simp only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,←mul_assoc,
        mul_inv_cancel₀ (by positivity : (√h)⁻¹^2 ≠ 0),one_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [g.coeFn_toLp 2 volume] with z he
      rw [he]

def packetCLM : 𝓢(Plane,ℂ) →L[ℂ] Ambient := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun g => packet g hh x ξ) ?_ ?_ ?_
  · intro f g
    apply Lp.ext
    filter_upwards [packet_ae (f+g) hh x ξ,packet_ae f hh x ξ,packet_ae g hh x ξ,
      Lp.coeFn_add (packet f hh x ξ) (packet g hh x ξ)] with z ha hf hg he
    simp only [ha,he,Pi.add_apply,hf,hg,state,add_apply,mul_add]
  · intro a f
    change packet (a • f) hh x ξ = a • packet f hh x ξ
    apply Lp.ext
    filter_upwards [packet_ae (a • f) hh x ξ,packet_ae f hh x ξ,
      Lp.coeFn_smul a (packet f hh x ξ)] with z ha hf he
    simp only [ha,he,Pi.smul_apply,hf,state,smul_apply,smul_eq_mul]
    ring
  · obtain ⟨k,C,hC,hb⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 2 (volume : Measure Plane)
    refine ⟨Finset.Iic (k,0),C,hC,fun g => ?_⟩
    rw [packet_norm]
    exact hb g

@[simp] theorem packetCLM_apply (g : 𝓢(Plane,ℂ)) :
    packetCLM hh x ξ g = packet g hh x ξ := rfl

theorem packet_sub_norm (g f : 𝓢(Plane,ℂ)) :
    ‖packet g hh x ξ - packet f hh x ξ‖ = ‖g.toLp 2 volume - f.toLp 2 volume‖ := by
  change ‖packetCLM hh x ξ g - packetCLM hh x ξ f‖ = _
  rw [← map_sub,packetCLM_apply,packet_norm]
  exact congrArg norm (map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane)) g f)

theorem packetCLM_injective : Function.Injective (packetCLM hh x ξ) := by
  intro g f hgf
  have h := packet_sub_norm hh x ξ g f
  rw [← packetCLM_apply,← packetCLM_apply,hgf,sub_self,norm_zero] at h
  exact SchwartzMap.injective_toLp 2 volume (sub_eq_zero.mp (norm_eq_zero.mp h.symm))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
