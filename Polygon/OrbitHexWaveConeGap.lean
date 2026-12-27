import Polygon.OrbitHexWaveAvoidance
import Polygon.OrbitHexWaveMask
import Polygon.Reference

/-! From a finite list of angular windows in an unrolled chart to
a nonstationary coordinate at the terminal packet. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Tangential
open scoped ContDiff

lemma ray_chord (x y : ℝ) :
    ‖ray 1 x - ray 1 y‖ = 2 * |sin ((x-y)/2)| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,sq_abs]
  have he : cos (x-y) = 1 - 2 * sin ((x-y)/2)^2 := by
    have ht := cos_two_mul' ((x-y)/2)
    rw [show 2*((x-y)/2) = x-y by ring] at ht
    linarith [sin_sq_add_cos_sq ((x-y)/2)]
  rw [cos_sub] at he
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,ray,sq_abs]
  linear_combination sin_sq_add_cos_sq x + sin_sq_add_cos_sq y - 2 * he

lemma separation {x y : ℝ} (hs : dist x y ≤ π) :
    dist x y / 2 ≤ ‖ray 1 x - ray 1 y‖ := by
  rw [ray_chord,Real.dist_eq] at *
  have hu := mul_le_sin (show 0 ≤ |(x-y)/2| by positivity)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  have hv : sin |(x-y)/2| ≤ |sin ((x-y)/2)| := by
    rcases le_total 0 ((x-y)/2) with hh | hh
    · rw [abs_of_nonneg hh];exact le_abs_self _
    · rw [abs_of_nonpos hh,sin_neg];exact neg_le_abs _
  have he := hu.trans hv
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  have hw : 1/2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ |x-y|/2)]

lemma coordinate (z : Plane) : ∃ i : Fin 2, ‖z‖ ≤ 2 * |z i| := by
  have he : ‖z‖^2 = (z 0)^2 + (z 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,sq_abs]
  rcases le_total |z 0| |z 1| with h | h
  · refine ⟨1,le_of_sq_le_sq ?_ (by positivity)⟩
    nlinarith [sq_abs (z 0),sq_abs (z 1),pow_le_pow_left₀ (abs_nonneg _) h 2]
  · refine ⟨0,le_of_sq_le_sq ?_ (by positivity)⟩
    nlinarith [sq_abs (z 0),sq_abs (z 1),pow_le_pow_left₀ (abs_nonneg _) h 2]

variable {a C δ t r s P Q R θ φ : ℝ} {v d y : Plane} {S : Finset ℝ}

theorem terminal_coordinate (w : Profile (C*a))
    (hon : ∀ c ∈ S, ∀ x, dist x c ≤ a → w.f x = 1) (hoff : w.f θ ≠ 1)
    (hS : δ/2 ≤ s → φ ∈ S ∧ dist θ φ ≤ π)
    (hv : ‖v‖ = 1) (hd : ‖d‖ = 1) (hr : δ ≤ r)
    (hδ : 0 < δ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) (ha' : a ≤ 1)
    (hangle : ‖ray 1 θ-v‖ ≤ a/8) (hP : 0 < P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hy : ‖r • ray 1 θ + t • v - y‖ ≤ δ*a/16) (htip : y - R • d = s • ray 1 φ) :
    ∃ i : Fin 2, P * δ * a ≤ 64 * R * |(P • v + Q • d) i| := by
  have hgap (hl : δ/2 ≤ s) : a/2 ≤ ‖ray 1 θ - ray 1 φ‖ := by
    obtain ⟨hh,hφ⟩ := hS hl
    have hm := lt_of_not_ge (fun h => hoff (hon φ hh θ h))
    exact le_trans (by linarith) (separation hφ)
  have he := terminal_gradient (ray_norm zero_le_one θ) hv (ray_norm zero_le_one φ)
    hd hr hδ hs ht (by positivity) (by linarith) hgap (by linarith)
    hP hQ hR (by linarith) htip
  obtain ⟨i,hi⟩ := coordinate (P • v + Q • d)
  exact ⟨i,by linarith [mul_le_mul_of_nonneg_left hi hR]⟩

end Polygon.Hexagon.Packet.Strict
