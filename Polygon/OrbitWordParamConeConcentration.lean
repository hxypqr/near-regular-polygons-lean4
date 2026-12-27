import Polygon.OrbitHexWaveRegionResponse

/-! # A positive approximate identity in the radial time coordinate

The polynomial kernel uses only integer Gaussian moments. Its normalized
average is therefore obtainable from finitely many heat kernels, and it
concentrates on the two preimages of a given radial time.
-/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Recovery
open Real Filter Topology MeasureTheory Set Weierstrass

variable {f : ℝ → Ambient} {B δ : ℝ}

def radial (s : ℝ) := exp (-(s^2))
def peak (t s : ℝ) := 1 - (radial s - radial t)^2
def bump (t : ℝ) (n : ℕ) (s : ℝ) := radial s * peak t s ^ n
def mass (t : ℝ) (n : ℕ) := ∫ s, bump t n s

lemma radial_pos (s : ℝ) : 0 < radial s := exp_pos _
lemma radial_le (s : ℝ) : radial s ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg s))

lemma radial_cont : Continuous radial := by unfold radial;fun_prop

lemma radial_int : Integrable radial := by
  unfold radial
  simpa only [neg_one_mul] using
    (integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num))

lemma peak_cont (t : ℝ) : Continuous (peak t) := by unfold peak radial; fun_prop

lemma peak_pos (t s : ℝ) : 0 < peak t s := by
  have h : -1 < radial s - radial t := by linarith [radial_pos s,radial_le t]
  have k : radial s - radial t < 1 := by linarith [radial_le s,radial_pos t]
  unfold peak
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]

lemma peak_le (t s : ℝ) : peak t s ≤ 1 := sub_le_self _ (sq_nonneg _)

lemma bump_pos (t : ℝ) (n : ℕ) (s : ℝ) : 0 < bump t n s :=
  mul_pos (radial_pos s) (pow_pos (peak_pos t s) _)

lemma bump_cont (t : ℝ) (n : ℕ) : Continuous (bump t n) :=
  radial_cont.mul ((peak_cont t).pow n)

lemma bump_int (t : ℝ) (n : ℕ) : Integrable (bump t n) := by
  refine radial_int.mono' (bump_cont t n).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (bump_pos t n s).le]
  exact mul_le_of_le_one_right (radial_pos s).le (pow_le_one₀ (peak_pos t s).le (peak_le t s))

lemma mass_pos (t : ℝ) (n : ℕ) : 0 < mass t n :=
  integral_pos_of_integrable_nonneg_nonzero (bump_cont t n) (bump_int t n)
    (fun s => (bump_pos t n s).le) (bump_pos t n t).ne'

lemma mass_lower (t : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, γ * q^n ≤ mass t n := by
  let h (s : ℝ) := radial s * max (peak t s - q) 0
  have hc : Continuous h := radial_cont.mul
    (((peak_cont t).sub continuous_const).max continuous_const)
  have hp (s : ℝ) : 0 ≤ h s := mul_nonneg (radial_pos s).le (le_max_right _ _)
  have hl (s : ℝ) : h s ≤ radial s := mul_le_of_le_one_right (radial_pos s).le
    (max_le (by linarith [peak_le t s]) zero_le_one)
  have hi : Integrable h := radial_int.mono' hc.aestronglyMeasurable (ae_of_all _ fun s =>
    by rw [Real.norm_of_nonneg (hp s)]; exact hl s)
  have h₀ : 0 < h t := by
    refine mul_pos (radial_pos _) (lt_max_of_lt_left ?_)
    simpa [peak] using sub_pos.mpr hq'
  refine ⟨∫ s, h s,integral_pos_of_integrable_nonneg_nonzero hc hi hp h₀.ne',?_⟩
  intro n
  rw [← integral_mul_const]
  apply integral_mono (hi.mul_const _) (bump_int _ _)
  intro s
  by_cases hq₀ : q ≤ peak t s
  · exact mul_le_mul (hl s) (pow_le_pow_left₀ hq hq₀ n) (pow_nonneg hq n) (radial_pos s).le
  · have he : h s = 0 := by
      unfold h
      rw [max_eq_right (sub_nonpos.mpr (not_le.mp hq₀).le),mul_zero]
    change h s * q^n ≤ _
    rw [he,zero_mul]
    exact (bump_pos t n s).le

end Polygon.Hexagon.Packet.Spectral.Recovery
