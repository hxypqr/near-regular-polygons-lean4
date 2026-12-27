import Polygon.OrbitHexWaveSommerfeldEnvelope

/-! Replacing a sharp aperture by any smooth window equal to one near
the travel time. All orders are uniform in the sector and spatial mask. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone

variable {C : Cutoff} {W : Slab} {t δ : ℝ}

def sharp (hc : Away C) (h δ : ℝ) := (near h δ).indicator (signal hc)

lemma sharp_int (hc : Away C) (h δ : ℝ) :
    Integrable (sharp hc h δ) := (signal hc).integrable.indicator (near_measurable h δ)

theorem aperture (ht : W.Captures t) (hc : Away C) (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h →
      (∫ τ, ‖sharp hc h δ τ - envelope W hc h t τ‖) ≤ M*h^k := by
  obtain ⟨B,hB,hb⟩ := gate_bound W
  obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff_ball.mp (gate_full W ht)
  let a := 2*π/(min δ r)
  have ha : 0 < a := by unfold a; positivity
  let F (τ : ℝ) := ‖τ‖^k * ‖signal hc τ‖
  have hi : Integrable F := (signal hc).integrable_pow_mul volume k
  have hw : 0 ≤ ∫ τ, F τ := integral_nonneg (fun _ => by unfold F; positivity)
  refine ⟨(∫ τ, F τ) * (a^k*(1+B)),by positivity,fun h hh => ?_⟩
  let c := a^k * (1+B) * h^k
  have he (τ) : ‖sharp hc h δ τ - envelope W hc h t τ‖ ≤ F τ * c := by
    by_cases hu : |2*π*h*τ| < min δ r
    · obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
      have hz := hg (t+2*π*h*τ) (by rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left]; exact h₂)
      rw [sharp,indicator_of_mem (show τ ∈ near h δ from h₁),envelope,hz,mul_one,sub_self,norm_zero]
      unfold F c
      positivity
    have hp : 1 ≤ a*h*‖τ‖ := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π*h)] at hu
      unfold a
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div (by positivity),Real.norm_eq_abs]
      exact le_of_not_gt hu
    have hl : ‖sharp hc h δ τ‖ ≤ ‖signal hc τ‖ := by
      by_cases hτ : τ ∈ near h δ <;> simp [sharp,hτ]
    calc
      _ ≤ ‖sharp hc h δ τ‖ + ‖envelope W hc h t τ‖ := norm_sub_le _ _
      _ ≤ ‖signal hc τ‖ + ‖signal hc τ‖ * B := by
        rw [envelope,norm_mul]
        exact add_le_add hl (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
      _ ≤ (a*h*‖τ‖)^k * (‖signal hc τ‖ + ‖signal hc τ‖ * B) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)
      _ = _ := by unfold F c; rw [mul_pow,mul_pow]; ring
  refine (integral_mono ((sharp_int hc h δ).sub (envelope_integrable W hc h t)).norm
    (hi.mul_const c) he).trans (le_of_eq ?_)
  rw [integral_mul_const]
  unfold c
  ring

end Polygon.Hexagon.Packet.Spectral.Window

