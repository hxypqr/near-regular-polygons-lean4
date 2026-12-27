import Polygon.OrbitWordParamConeJetPacketTest
import Polygon.OrbitWordParamConeJetPacketChart

/-! # Integrability of the gate-localized physical testing functional -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open SchwartzMap Wall
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}


namespace Moving

lemma trimmed_state_integrable (g : 𝓢(Plane,ℂ)) (m : ℕ) (hh : 0 < h) (x ξ : Plane) :
    Integrable (state (trimmed g m h) h x ξ) := by
  let V := (fun z : Plane => (√h)⁻¹ • (z-x)) ⁻¹' closedBall 0 (3*packetRadius m h)
  have hv : MeasurableSet V := measurableSet_closedBall.preimage (by fun_prop)
  have he : state (trimmed g m h) h x ξ = V.indicator (state g h x ξ) := by
    funext z
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz,state,trimmed,indicator_of_mem (mem_preimage.mp hz)]
      rfl
    rw [indicator_of_notMem hz,state,trimmed,indicator_of_notMem
      (show (√h)⁻¹ • (z-x) ∉ closedBall 0 (3*packetRadius m h) from hz),mul_zero]
  rw [he]
  exact (state_integrable g hh x ξ).indicator hv

theorem physical_integrable {U : Set Plane} {o : Plane} {L : ℝ} {f : Plane → ℂ}
    (hh : 0 < h) (g : 𝓢(Plane,ℂ)) (y ξ : Plane) (hl : 0 ≤ L)
    (hf : SymbolAt (dephase o h κ f) d L U)
    (hu : ∀ u ∈ tsupport (trimmed g m h), y+√h • u ∈ U) :
    Integrable (fun p => f p * state (trimmed g m h) h y ξ p) := by
  classical
  let V := (fun p : Plane => (√h)⁻¹ • (p-y)) ⁻¹' tsupport (trimmed g m h)
  have hv : IsClosed V := (isClosed_tsupport _).preimage (by fun_prop)
  have hsub : V ⊆ U := by
    intro p hp
    have hp' := hu _ (mem_preimage.mp hp)
    rwa [smul_inv_smul₀ (sqrt_pos.mpr hh).ne',add_sub_cancel] at hp'
  have hc : ContinuousOn f V := by
    have he : f = fun p => phase (κ*dist p o/h) * dephase o h κ f p := by
      funext p
      rw [dephase,mul_inv_cancel_left₀ (show phase (κ*dist p o/h) ≠ 0 from Complex.exp_ne_zero _)]
    rw [he]
    exact (show Continuous (fun p => phase (κ*dist p o/h)) by
      unfold phase;fun_prop).continuousOn.mul (fun p hp =>
        (hf _ (hsub hp)).1.continuousAt.continuousWithinAt)
  have hm : Measurable (V.indicator f) :=
    hc.measurable_piecewise continuousOn_const hv.measurableSet
  have hb (p : Plane) : ‖V.indicator f p‖ ≤ L := by
    by_cases hp : p ∈ V
    · rw [indicator_of_mem hp]
      have hh' := hf.value (hsub hp)
      rwa [dephase,norm_mul,norm_inv,norm_phase,inv_one,one_mul] at hh'
    rw [indicator_of_notMem hp,norm_zero]
    exact hl
  have hi := trimmed_state_integrable g m hh y ξ
  have hg : Integrable (fun p => V.indicator f p * state (trimmed g m h) h y ξ p) := by
    refine (hi.norm.const_mul L).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)
  apply hg.congr
  filter_upwards with p
  by_cases hp : p ∈ V
  · rw [indicator_of_mem hp]
  have hz : trimmed g m h ((√h)⁻¹ • (p-y)) = 0 := image_eq_zero_of_notMem_tsupport hp
  simp only [state,hz,mul_zero]

end Moving

end Polygon.Transfer.NormalForm.Sectors.Coherent
