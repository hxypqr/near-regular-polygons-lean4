import Polygon.OrbitWordParamConeResponse

/-! # Strong time-filtered approximation by finite heat combinations -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Recovery
open Real Filter Topology MeasureTheory Set Weierstrass

variable {f : ℝ → Ambient} {B δ : ℝ}

open Tail Transfer

lemma mass_cont (n : ℕ) : Continuous (fun t => mass t n) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t => bump t n) (f := bump t n) radial
    (Eventually.of_forall fun u => (bump_cont u n).aestronglyMeasurable)
    (Eventually.of_forall fun u => ae_of_all _ fun s => ?_) radial_int ?_
  · rw [Real.norm_of_nonneg (bump_pos u n s).le]
    exact mul_le_of_le_one_right (radial_pos s).le
      (pow_le_one₀ (peak_pos u s).le (peak_le u s))
  · filter_upwards with s
    have hc : Continuous (fun u => bump u n s) := by unfold bump peak radial;fun_prop
    exact hc.continuousAt

lemma iterate_cont (A : ℕ → Ambient) (n k : ℕ) :
    Continuous (fun t => iterate t A n k) := by
  induction n generalizing k with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [iterate]
    exact (((continuous_const.sub (radial_cont.pow 2)).smul (ih k)).add
      ((continuous_const.mul radial_cont).smul (ih (k+1)))).sub (ih (k+2))

lemma approximate_cont (H : ℝ → Ambient) (n : ℕ) :
    Continuous (fun t => approximate H t n) :=
  ((mass_cont n).inv₀ (fun t => (mass_pos t n).ne')).smul (iterate_cont _ _ _)

lemma bounded (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B)
    {H : ℝ → Ambient} (hH : ∀ a, 0 < a → H a = ∫ s, coeff a s • f s)
    (t : ℝ) (n : ℕ) : ‖approximate H t n‖ ≤ B := by
  simp only [approximate,iterate_eq hc hb hH,lifted,pow_zero,one_mul]
  have hp := mass_pos t n
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  unfold mass
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((bump_int _ _).mul_const B) (ae_of_all _ fun s => ?_)
  rw [norm_smul,Real.norm_of_nonneg (bump_pos _ _ _).le]
  exact mul_le_mul_of_nonneg_left (hb _) (bump_pos _ _ _).le

def filtered (H : ℝ → Ambient) {D : Cutoff} (hD : Away D) (h ρ t : ℝ) (n : ℕ) :=
  ∫ τ in near h ρ, signal hD τ • approximate H (t + 2*π*h*τ) n

theorem filtered_limit {J : ℝ → Plane → Plane → ℝ} {m : FilterMask} {v : Ambient}
    (hr : Region.Response J m v f) {D : Cutoff} (hD : Away D) (h ρ t : ℝ) :
    Tendsto (filtered (heat J m v) hD h ρ t) atTop
      (𝓝 (∫ τ in near h ρ, signal hD τ • f (t + 2*π*h*τ))) := by
  obtain ⟨B,hB⟩ := hr.2.2.1
  have hc : Continuous (fun τ => t + 2*π*h*τ) := by fun_prop
  refine tendsto_integral_of_dominated_convergence
    (F := fun n τ => signal hD τ • approximate (heat J m v) (t + 2*π*h*τ) n)
    (fun τ => ‖signal hD τ‖*B)
    (fun n => ((signal hD).continuous.smul ((approximate_cont _ n).comp hc)).aestronglyMeasurable)
    ((signal hD).integrable.norm.mul_const B).integrableOn ?_ ?_
  · intro n
    filter_upwards with τ
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (bounded hr.1 hB (heat_eq hr) _ n) (norm_nonneg _)
  · filter_upwards with τ
    exact (response_limit hr _).const_smul (signal hD τ)

end Polygon.Hexagon.Packet.Spectral.Recovery
