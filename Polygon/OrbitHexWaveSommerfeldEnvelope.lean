import Polygon.OrbitWordParamConeGateTest

/-! Frequency representation of a smooth time aperture. The normalising
factor is exactly the reciprocal of 2πh in physical time. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone

variable {C : Cutoff} (W : Slab)

def gate (u : ℝ) := (Ioc W.lo W.hi).indicator W.χ u

theorem gate_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖gate W u‖ ≤ B := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc W.lo W.hi) W.smooth.continuous.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun u => ?_⟩
  by_cases h : u ∈ Ioc W.lo W.hi
  · rw [gate,indicator_of_mem h]
    exact (hm u (Ioc_subset_Icc_self h)).trans (le_max_left _ _)
  rw [gate,indicator_of_notMem h,norm_zero]
  exact le_max_right _ _

lemma gate_measurable : Measurable (gate W) :=
  W.smooth.continuous.measurable.indicator measurableSet_Ioc

lemma gate_full {t : ℝ} (ht : W.Captures t) :
    gate W =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [Ioo_mem_nhds ht.low ht.high,ht.plateau] with u hu he
  rw [gate,indicator_of_mem (Ioo_subset_Ioc_self hu),he]

def envelope (hc : Away C) (h t τ : ℝ) :=
  signal hc τ * gate W (t+2*π*h*τ)

lemma envelope_integrable (hc : Away C) (h t : ℝ) :
    Integrable (envelope W hc h t) := by
  obtain ⟨B,_,hb⟩ := gate_bound W
  refine ((signal hc).integrable.norm.mul_const B).mono' ?_ ?_
  · exact ((signal hc).continuous.measurable.mul
      ((gate_measurable W).comp (show Measurable (fun τ => t+2*π*h*τ) by fun_prop))).aestronglyMeasurable
  filter_upwards with τ
  rw [envelope,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem rescale (hc : Away C) {h : ℝ} (hh : 0 < h) (t : ℝ) (F : ℝ → ℂ) :
    (∫ τ, envelope W hc h t τ * F (t+2*π*h*τ)) =
      (2*π*h)⁻¹ • ∫ u in Ioc W.lo W.hi, signal hc ((u-t)/(2*π*h)) * (W.χ u * F u) := by
  let a := 2*π*h
  have ha : 0 < a := by unfold a; positivity
  let G (u : ℝ) := signal hc ((u-t)/a) * (gate W u * F u)
  have he (τ) : envelope W hc h t τ * F (t+2*π*h*τ) = G (t+a*τ) := by
    unfold G envelope
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ ha.ne',mul_assoc]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun u => G (t+u)) a,abs_of_pos (inv_pos.mpr ha),
    integral_add_left_eq_self,← integral_indicator measurableSet_Ioc]
  apply congrArg (fun z : ℂ => a⁻¹ • z)
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Ioc W.lo W.hi <;> simp [G,gate,hu,a]

end Polygon.Hexagon.Packet.Spectral.Window

