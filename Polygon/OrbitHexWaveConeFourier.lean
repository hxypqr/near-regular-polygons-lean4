import Polygon.OrbitHexWaveConeDistribution
import Polygon.OrbitHexWaveConeSmooth

/-! The leading amplitude of the actual positive-time cone integral.
The remainder is uniform for all positive frequencies bounded away
from zero, with the angle and radii fixed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology MeasureTheory Set Transfer
open scoped ContDiff

variable {n : ℕ} {ψ r s : ℝ}

def weakStep (n : ℕ) (ψ r s : ℝ) (d : ℝ) (χ : ℝ → ℂ) (q : ℝ) :=
  response (fun t => ↑(after n ψ r s t)) d χ q

theorem weakStep_bound (hn : 5 ≤ n)
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) (hr : 0 < r) (hs : 0 < s) :
    ∃ d : ℝ, 0 < d ∧ ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → χ 0 = 1 → χ d = 0 →
      ∃ B : ℝ, ∀ q : ℝ, |q| *
        ‖weakStep n ψ r s d χ q - ↑(cone n ψ / (2*√(r*s)))‖ ≤ B := by
  obtain ⟨d,hd,F,hF⟩ := front_interval h hr hs
  refine ⟨d,hd,fun χ hχ hl hh => ?_⟩
  have ha (t : ℝ) (ht : t ∈ Icc 0 d) := (hF t ht).1
  have hu : F 0 = ↑(cone n ψ / (2*√(r*s))) := by
    rw [(hF 0 ⟨le_rfl,hd.le⟩).2,after,show offset r s 0 = 0 by simp [offset],
      coefficient_zero hn h hr hs]
  have hb (t : ℝ) (ht : t ∈ Icc 0 d) : ContDiffAt ℝ ∞ (deriv F * χ) t :=
    (ha t ht).deriv.contDiffAt.mul hχ.contDiffAt
  obtain ⟨B,hB⟩ := tail_bound hd hb
  refine ⟨B, fun q => ?_⟩
  have he : weakStep n ψ r s d χ q = response F d χ q := by
    unfold weakStep response
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hd.le] at ht
    dsimp only
    rw [(hF t ht).2]
  rw [he,step_response hd ha hχ hl hh,hu,add_sub_cancel_left]
  exact hB _

theorem principal_local (hn : 5 ≤ n)
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) (hr : 0 < r) (hs : 0 < s) :
    ∃ d : ℝ, 0 < d ∧ ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → χ 0 = 1 → χ d = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ h ρ w : ℝ, 0 < h → ε ≤ ρ →
        ‖(w/π) • weakStep n ψ r s d χ (ρ/h) - ↑(w * cone n ψ / (2*π*√(r*s)))‖ ≤
          |w| * C * h := by
  obtain ⟨d,hd,hχ⟩ := weakStep_bound hn h hr hs
  refine ⟨d,hd,fun χ hχ' hl hh ε hε => ?_⟩
  obtain ⟨B,hB⟩ := hχ χ hχ' hl hh
  refine ⟨|B|/(π*ε),by positivity,fun H ρ w hH hρ => ?_⟩
  have hu := hB (ρ/H)
  have hp := hε.trans_le hρ
  rw [abs_of_pos (div_pos hp hH),div_mul_eq_mul_div,div_le_iff₀ hH] at hu
  have he : (↑(w * cone n ψ / (2*π*√(r*s))):ℂ) =
      (w/π) • (↑(cone n ψ / (2*√(r*s))):ℂ) := by
    rw [Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    ring
  rw [he,← smul_sub,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos Real.pi_pos]
  have hu' := ((mul_le_mul_of_nonneg_right hρ (norm_nonneg _)).trans hu).trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) hH.le)
  have hu'' := mul_le_mul_of_nonneg_left hu' (abs_nonneg w)
  field_simp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hu''

end Polygon.Hexagon.Packet.Front
