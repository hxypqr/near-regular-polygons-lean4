import Polygon.OrbitWordParamConeJetPacketLinear

/-! # Removing the cutoff using only the order-zero bound on the physical kernel -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real Metric
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate ContDiff
open SchwartzMap Wall OrbitMark
variable {a : Plane → ℂ} {v ξ y : Plane} {r R M c h t κ q : ℝ} {m d k : ℕ}

namespace Moving
variable {n : ℕ} [NeZero n] {z : space n} {V : Region} {l : Option (Fin n)} {x : Plane}
    {U : Set Plane} {o : Plane} {L : ℝ} {f : Plane → ℂ} {D : FilterMask}


lemma masked_l1 {v : Ambient} (hv : Integrable (⇑v) volume)
    (hD : ∀ᵐ p ∂volume, ‖D.f p‖ ≤ 1) (hs : Function.support D.f ⊆ U)
    (hm : MeasurableSet U) {A : Set Plane} (ha : MeasurableSet A)
    (hl : 0 ≤ L) (hf : SymbolAt (dephase o h κ f) d L (U ∩ A)) :
    IntegrableOn (fun p => f p * D.multiplier v p) A ∧
    ‖∫ p in A, f p * D.multiplier v p‖ ≤ L * ∫ p, ‖v p‖ := by
  classical
  have hc : ContinuousOn f (U ∩ A) := by
    have he : f = fun p => phase (κ*dist p o/h) * dephase o h κ f p := by
      funext p
      rw [dephase,mul_inv_cancel_left₀ (show phase (κ*dist p o/h) ≠ 0 from Complex.exp_ne_zero _)]
    rw [he]
    exact (show Continuous (fun p => phase (κ*dist p o/h)) by
      unfold phase;fun_prop).continuousOn.mul (fun p hp =>
        (hf _ hp).1.continuousAt.continuousWithinAt)
  have hm' : Measurable ((U ∩ A).indicator f) := by
    convert! hc.measurable_piecewise (continuousOn_const (c:=(0:ℂ))) (hm.inter ha) using 1
    ext p
    by_cases hp : p ∈ U ∩ A <;> simp [hp]
  let F := fun p => (U ∩ A).indicator f p * D.multiplier v p
  have he : A.indicator (fun p => f p * D.multiplier v p) =ᵐ[volume] F := by
    filter_upwards [D.clip_ae v] with p hp
    unfold F
    by_cases h₁ : p ∈ A
    · rw [indicator_of_mem h₁]
      by_cases h₂ : p ∈ U
      · rw [indicator_of_mem (show p ∈ U ∩ A from ⟨h₂,h₁⟩)]
      have h₃ : D.f p = 0 := by_contra fun h => h₂ (hs h)
      change f p * D.clip v p = _ * D.clip v p
      rw [hp,h₃,zero_mul,mul_zero,mul_zero]
    rw [indicator_of_notMem h₁,indicator_of_notMem
      (show p ∉ U ∩ A from fun hh => h₁ hh.2),zero_mul]
  have hb : ∀ᵐ p ∂volume, ‖F p‖ ≤ L * ‖v p‖ := by
    filter_upwards [hD,D.clip_ae v] with p hd hp
    change ‖(U ∩ A).indicator f p * D.clip v p‖ ≤ _
    rw [hp,norm_mul,norm_mul]
    apply mul_le_mul _ (mul_le_of_le_one_left (norm_nonneg _) hd) (by positivity) hl
    by_cases hu : p ∈ U ∩ A
    · rw [indicator_of_mem hu]
      have h' := hf.value hu
      rwa [dephase,norm_mul,norm_inv,norm_phase,inv_one,one_mul] at h'
    rw [indicator_of_notMem hu,norm_zero]
    exact hl
  rw [← integrable_indicator_iff ha,← integral_indicator ha,integral_congr_ae he]
  refine ⟨Integrable.congr ?_ he.symm,(norm_integral_le_of_norm_le
    (hv.norm.const_mul L) hb).trans_eq (integral_const_mul _ _)⟩
  exact (hv.norm.const_mul L).mono' (hm'.aestronglyMeasurable.mul
    (Lp.stronglyMeasurable (D.multiplier v)).aestronglyMeasurable) hb

theorem masked_loss {v w : Ambient} (hw : Integrable (⇑w) volume)
    (hv : Integrable (⇑(v-w)) volume) (hq : (∫ p, ‖(v-w) p‖) ≤ M)
    (hD : ∀ᵐ p ∂volume, ‖D.f p‖ ≤ 1) (hs : Function.support D.f ⊆ U)
    (hm : MeasurableSet U) {A : Set Plane} (ha : MeasurableSet A)
    (hl : 0 ≤ L) (hf : SymbolAt (dephase o h κ f) d L (U ∩ A)) :
    ‖∫ p in A, f p * D.multiplier v p‖ ≤
    ‖∫ p in A, f p * D.multiplier w p‖ + L*M := by
  have hi := (masked_l1 hw hD hs hm ha hl hf).1
  obtain ⟨hj,hb⟩ := masked_l1 hv hD hs hm ha hl hf
  have he : (fun p => f p * D.multiplier v p) =ᵐ[volume.restrict A]
      (fun p => f p * D.multiplier w p + f p * D.multiplier (v-w) p) := by
    refine ae_restrict_of_ae ?_
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (D.multiplier v) (D.multiplier w)] with p hp
    rw [hp,Pi.sub_apply]
    ring
  rw [integral_congr_ae he,integral_add hi hj]
  exact (norm_add_le ..).trans (add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left hq hl)))

end Moving
end Polygon.Transfer.NormalForm.Sectors.Coherent
