import Polygon.Basic

/-! Quantitative avoidance of a developed tip and the resulting lower
bound for the phase gradient in the incoming chart. We use chord
distance on the unit circle, so no angle branch needs to be chosen. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v w d y : E} {r t a s P Q R δ : ℝ}

lemma angular_chord (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * ‖u-w‖ ≤ 2 * ‖r • u - s • w‖ := by
  have h₁ := abs_norm_sub_norm_le (r • u) (s • w)
  rw [norm_smul,norm_smul,hu,hw,Real.norm_of_nonneg hr,
    Real.norm_of_nonneg hs,mul_one,mul_one] at h₁
  have h₂ := dist_triangle (r • u) (s • w) (r • w)
  simp only [dist_eq_norm] at h₂
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,hw,Real.norm_of_nonneg hr,
    Real.norm_eq_abs,mul_one,abs_sub_comm s r] at h₂
  linarith

lemma miss (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hr : δ ≤ r) (hd : 0 < δ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) (ha' : a ≤ 1)
    (hgap : δ/2 ≤ s → a ≤ ‖u-w‖) (hv : ‖u-v‖ ≤ a/4) :
    δ*a/4 ≤ ‖r • u + t • v - s • w‖ := by
  have hr' : 0 < r := hd.trans_le hr
  have h₁ : (r+t)*a ≤ 2 * ‖(r+t) • u - s • w‖ := by
    by_cases hl : δ/2 ≤ s
    · exact (mul_le_mul_of_nonneg_left (hgap hl) (by positivity)).trans
        (angular_chord hu hw (by positivity) hs)
    · have hh := norm_sub_norm_le ((r+t) • u) (s • w)
      rw [norm_smul,norm_smul,hu,hw,Real.norm_of_nonneg (by positivity : 0 ≤ r+t),
        Real.norm_of_nonneg hs,mul_one,mul_one] at hh
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ r+t) ha']
  have h₂ := dist_triangle ((r+t) • u) (r • u + t • v) (s • w)
  simp only [dist_eq_norm] at h₂
  rw [show (r+t) • u - (r • u + t • v) = t • (u-v) by
    rw [add_smul,smul_sub]; abel,norm_smul,Real.norm_of_nonneg ht] at h₂
  linarith [mul_le_mul_of_nonneg_left hv ht,mul_le_mul_of_nonneg_right hr ha.le,
    mul_nonneg ht ha.le,mul_pos hd ha]

theorem terminal_gradient (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hd : ‖d‖ = 1) (hr : δ ≤ r) (hδ : 0 < δ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 < a) (ha' : a ≤ 1) (hgap : δ/2 ≤ s → a ≤ ‖u-w‖)
    (hangle : ‖u-v‖ ≤ a/4) (hP : 0 < P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hy : ‖r • u + t • v - y‖ ≤ δ*a/8) (htip : y - R • d = s • w) :
    P * δ * a ≤ 16 * R * ‖P • v + Q • d‖ := by
  have he := miss hu hw hr hδ hs (add_nonneg ht hR) ha ha' hgap hangle
  have h₁ : δ*a/8 ≤ R * ‖v+d‖ := by
    have hl : r • u + (t+R) • v - s • w = (r • u + t • v - y) + R • (v+d) := by
      rw [← htip,add_smul,smul_add]
      abel
    rw [hl] at he
    have hh := norm_add_le (r • u + t • v - y) (R • (v+d))
    rw [norm_smul,Real.norm_of_nonneg hR] at hh
    linarith
  have h₂ := angular_chord hv (show ‖-d‖ = 1 by rw [norm_neg,hd]) hP.le hQ
  rw [smul_neg,sub_neg_eq_add,sub_neg_eq_add] at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ hP.le,mul_le_mul_of_nonneg_left h₂ hR]

end Polygon.Hexagon.Packet.Strict
