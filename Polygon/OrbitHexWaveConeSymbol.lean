import Polygon.OrbitHexWaveConeFourier
import Polygon.OrbitHexWaveConeFrequency

/-! Symbol control of the actual front after distributional differentiation.
The k-th frequency derivative of the remainder satisfies an estimate
by Cₖ h |ρ|^(-k-1) for every nonzero ρ. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Set Transfer
open scoped ContDiff

variable {n : ℕ} {ψ r s : ℝ}

def difference (n : ℕ) (ψ r s d : ℝ) (χ : ℝ → ℂ) (h ρ : ℝ) :=
  weakStep n ψ r s d χ (ρ/h) - ↑(cone n ψ / (2*√(r*s)))

theorem symbol (hn : 5 ≤ n)
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) (hr : 0 < r) (hs : 0 < s) :
    ∃ d : ℝ, 0 < d ∧ ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → χ 0 = 1 →
      χ =ᶠ[𝓝 d] (0:ℝ → ℂ) →
      ∀ k : ℕ, ∃ B : ℝ, ∀ H ρ : ℝ, 0 < H →
        |ρ|^(k+1) * ‖iteratedDeriv k (difference n ψ r s d χ H) ρ‖ ≤ B * H := by
  obtain ⟨d,hd,F,hF⟩ := front_interval h hr hs
  refine ⟨d,hd,fun χ hχ hl hh k => ?_⟩
  have ha (t : ℝ) (ht : t ∈ Icc 0 d) := (hF t ht).1
  have hu : F 0 = ↑(cone n ψ / (2*√(r*s))) := by
    rw [(hF 0 ⟨le_rfl,hd.le⟩).2,after,show offset r s 0 = 0 by simp [offset],
      coefficient_zero hn h hr hs]
  have hb (t : ℝ) (ht : t ∈ Icc 0 d) : ContDiffAt ℝ ∞ (deriv F * χ) t :=
    (ha t ht).deriv.contDiffAt.mul hχ.contDiffAt
  have hz : deriv F * χ =ᶠ[𝓝 d] (0:ℝ → ℂ) := by
    filter_upwards [hh] with t ht
    simp [ht]
  have he (H : ℝ) : difference n ψ r s d χ H = bandTail (deriv F * χ) d H := by
    ext1 ρ
    have hw : weakStep n ψ r s d χ (ρ/H) = response F d χ (ρ/H) := by
      unfold weakStep response
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hd.le] at ht
      dsimp only
      rw [(hF t ht).2]
    rw [difference,hw,step_response hd ha hχ hl hh.self_of_nhds,hu,add_sub_cancel_left]
    rfl
  simp_rw [he]
  exact bandTail_estimate hd hb hz k

end Polygon.Hexagon.Packet.Front
