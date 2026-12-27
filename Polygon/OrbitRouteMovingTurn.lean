import Polygon.OrbitRouteMovingGate

/-! # Exact transformation of packets at a reflected chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {h : ℝ} {S : Set 𝓢(Plane,ℂ)}

def turn (L : Plane ≃ₗᵢ[ℝ] Plane) (g : 𝓢(Plane,ℂ)) : 𝓢(Plane,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.toContinuousLinearEquiv g

theorem turn_bounded (hs : Bornology.IsVonNBounded ℂ S) :
    Bornology.IsVonNBounded ℂ (⋃ L : Plane ≃ₗᵢ[ℝ] Plane, turn L '' S) := by
  apply (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mpr
  rintro ⟨l,k⟩
  obtain ⟨M,hM,hg⟩ := bounded_derivatives hs l k
  refine ⟨M+1,by positivity,fun f hf => lt_of_le_of_lt
    (SchwartzMap.seminorm_le_bound ℂ l k f hM ?_) (lt_add_one _)⟩
  obtain ⟨L,g,hg',rfl⟩ := mem_iUnion.mp hf
  intro u
  change ‖u‖^l * ‖iteratedFDeriv ℝ k (g ∘ L) u‖ ≤ M
  rw [L.norm_iteratedFDeriv_comp_right]
  simpa only [L.norm_map] using hg g hg' (L u)

def shiftPhase (e : Plane ≃ᵢ Plane) (h : ℝ) (ξ : Plane) :=
  phase (2*π*⟪e 0,carrier h ξ⟫_ℝ)

theorem state_turn (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane,ℂ)) (h : ℝ) (x ξ p : Plane) :
    state g h x ξ (e p) = shiftPhase e h ξ *
      state (turn e.toRealLinearIsometryEquiv g) h (e.symm x)
        (e.toRealLinearIsometryEquiv.symm ξ) p := by
  let L := e.toRealLinearIsometryEquiv
  have ht : L ((√h)⁻¹ • (p - e.symm x)) = (√h)⁻¹ • (e p-x) := by
    rw [map_smul,Shear.Billiard.Angular.linear_transport,e.apply_symm_apply]
  have hc : L (carrier h (L.symm ξ)) = carrier h ξ := by
    rw [carrier,carrier,map_smul,L.apply_symm_apply]
  have he : ⟪e p,carrier h ξ⟫_ℝ =
      ⟪e 0,carrier h ξ⟫_ℝ + ⟪p,carrier h (L.symm ξ)⟫_ℝ := by
    rw [← L.inner_map_map p (carrier h (L.symm ξ)),hc]
    change _ = _ + ⟪e p - e 0,carrier h ξ⟫_ℝ
    rw [inner_sub_left]
    ring
  have hu : ⇑(turn e.toRealLinearIsometryEquiv g) = g ∘ L := rfl
  rw [state,state,shiftPhase,hu,Function.comp_apply,ht,he,mul_add,phase_add]
  simp only [L,mul_assoc]

theorem pull_packet (e : Plane ≃ᵢ Plane) (g : 𝓢(Plane,ℂ)) (hh : 0 < h) (x ξ : Plane) :
    Region.pull e (packet g hh x ξ) = shiftPhase e h ξ •
      packet (turn e.toRealLinearIsometryEquiv g) hh (e.symm x)
        (e.toRealLinearIsometryEquiv.symm ξ) := by
  let v := packet (turn e.toRealLinearIsometryEquiv g) hh (e.symm x)
    (e.toRealLinearIsometryEquiv.symm ξ)
  apply Lp.ext
  filter_upwards [Region.pull_ae e (packet g hh x ξ),
    (Region.preserving e).quasiMeasurePreserving.ae (packet_ae g hh x ξ),
    Lp.coeFn_smul (shiftPhase e h ξ) v,
    packet_ae (turn e.toRealLinearIsometryEquiv g) hh (e.symm x)
      (e.toRealLinearIsometryEquiv.symm ξ)] with p ha hb hc hd
  exact ha.trans (hb.trans ((state_turn e g h x ξ p).trans
    ((congrArg (shiftPhase e h ξ * ·) hd.symm).trans hc.symm)))

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

