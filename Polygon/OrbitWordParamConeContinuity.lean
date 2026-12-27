import Polygon.OrbitWordParamConeFiltered

/-! # Stability of the Gaussian reconstruction under moving input vectors -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Recovery
open Real Filter Topology MeasureTheory Set Weierstrass

variable {f : ℝ → Ambient} {B δ : ℝ}

open Tail Transfer

lemma integral_form {H : ℝ → Ambient} (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B)
    (hH : ∀ a, 0 < a → H a = ∫ s, coeff a s • f s) (t : ℝ) (n : ℕ) :
    approximate H t n = (mass t n)⁻¹ • ∫ s, bump t n s • f s := by
  simp only [approximate,iterate_eq hc hb hH,lifted,pow_zero,one_mul]

variable {m : FilterMask} {J : ℝ → Plane → Plane → ℝ}
    {W : ℝ → Operators Ambient} {u : ℕ → Ambient} {v : Ambient}

def recWave (J : ℝ → Plane → Plane → ℝ) (m : FilterMask) (t : ℝ) (n : ℕ) (v : Ambient) :=
  approximate (heat J m v) t n

lemma stable (hr : ∀ v, Region.Response J m v (fun s => W s v))
    (hb : ∀ s v, ‖W s v‖ ≤ 2*‖v‖) (t : ℝ) (n : ℕ) (v w : Ambient) :
    ‖recWave J m t n v - recWave J m t n w‖ ≤ 2*‖v-w‖ := by
  have hw (v) := weighted_int (hr v).1 (fun s => hb s v) t n
  have h (v) := integral_form (hr v).1 (fun s => hb s v) (heat_eq (hr v)) t n
  have h₀ := bounded (hr (v-w)).1 (fun s => hb s (v-w)) (heat_eq (hr (v-w))) t n
  rw [h] at h₀
  simp only [map_sub,smul_sub] at h₀
  rw [recWave,recWave,h,h,← smul_sub,← integral_sub (hw v) (hw w)]
  exact h₀

theorem strong_varying (hr : ∀ v, Region.Response J m v (fun s => W s v))
    (hb : ∀ s v, ‖W s v‖ ≤ 2*‖v‖) (hu : Tendsto u atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun n => recWave J m t n (u n)) atTop (𝓝 (W t v)) := by
  have h₀ : Tendsto (fun n => recWave J m t n (u n) - recWave J m t n v) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => stable hr hb t n (u n) v)
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (2:ℝ)
  have hv : Tendsto (fun n => recWave J m t n v) atTop (𝓝 (W t v)) :=
    response_limit (hr v) t
  simpa only [sub_add_cancel,zero_add] using h₀.add hv

theorem filter_varying (hr : ∀ v, Region.Response J m v (fun s => W s v))
    (hb : ∀ s v, ‖W s v‖ ≤ 2*‖v‖) (hu : Tendsto u atTop (𝓝 v))
    {D : Cutoff} (hD : Away D) (h ρ t : ℝ) :
    Tendsto (fun n => filtered (heat J m (u n)) hD h ρ t n) atTop
      (𝓝 (∫ τ in near h ρ, signal hD τ • W (t + 2*π*h*τ) v)) := by
  have hc : Continuous (fun τ => t + 2*π*h*τ) := by fun_prop
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun n τ => signal hD τ • recWave J m (t + 2*π*h*τ) n (u n))
    (fun τ => ‖signal hD τ‖*(2*(‖v‖+1)))
    (Eventually.of_forall fun n =>
      ((signal hD).continuous.smul ((approximate_cont _ n).comp hc)).aestronglyMeasurable)
    ?_ ((signal hD).integrable.norm.mul_const _).integrableOn ?_
  · filter_upwards [hu.norm.eventually (eventually_lt_nhds (show ‖v‖ < ‖v‖ + 1 by linarith))]
      with n hn
    filter_upwards with τ
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (bounded (hr (u n)).1 (fun s => hb s _) (heat_eq (hr (u n))) _ n).trans
      (mul_le_mul_of_nonneg_left hn.le (by norm_num))
  · filter_upwards with τ
    exact (strong_varying hr hb hu _).const_smul (signal hD τ)

end Polygon.Hexagon.Packet.Spectral.Recovery
