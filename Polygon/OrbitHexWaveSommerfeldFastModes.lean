import Polygon.OrbitHexWaveSommerfeldFastBand

/-! All powers of the rescaled frequency are uniformly controlled,
including orders above the Weyl exponent. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Transfer Tail NormalForm.Cone

variable {C : Cutoff} (W : Slab) (hc : Away C)

lemma single_rapid (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s h ξ : ℝ, 0 < h → h ≤ 1 →
      ‖single W hc h s ξ‖ * (h * |ξ|)^n ≤ M := by
  obtain ⟨M,hM,hm⟩ := Dilate.rapid (signal hc) (gate W) (gate_smooth W) (gate_compact W) n
  refine ⟨M,hM,fun s h ξ hh hu => ?_⟩
  let w := (↑(-(2*π*h)*ξ) : ℂ) * Complex.I
  have hw : h * |ξ| ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_mul,norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh.le (by linarith [pi_gt_three]))
      (abs_nonneg _)
  have hv : |2*π*h| ≤ 2*π := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hu
  rw [single]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw n) (norm_nonneg _)).trans
    (hm s (2*π*h) hv (fun τ => phase (-(s + 2*π*h*τ) * ξ)) w
      (fun _ => norm_phase _) ?_)
  intro τ
  have hp := (((((hasDerivAt_id' τ).const_mul (2*π*h)).const_add s).neg).mul_const ξ)
  simpa only [mul_one,phase,w] using! (hp.ofReal_comp.mul_const Complex.I).cexp

theorem smooth_rapid (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (h s : ℝ) (i : ℕ), 0 < h → h ≤ 1 →
      ‖smoothCoeff K W hc h s i‖ * (h * speed K i)^n ≤ M := by
  obtain ⟨M,hM,hm⟩ := single_rapid W hc n
  refine ⟨M+M,by positivity,fun K h s i hh hd => ?_⟩
  have hs : 0 ≤ speed K i := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (mul_nonneg hh.le hs) n)).trans ?_
  rw [add_mul]
  have hp := hm s h (speed K i) hh hd
  have hn := hm s h (-speed K i) hh hd
  rw [abs_of_nonneg hs] at hp
  rw [abs_neg,abs_of_nonneg hs] at hn
  exact add_le_add hp hn

lemma scalar_cap (K : Body) (h t : ℝ) (i : ℕ) :
    ‖smoothCoeff K W hc h t i‖ ≤ cap W hc :=
  (scalar_bound (smooth_diagonal K W hc h t) i).trans (smooth_norm W hc K h t)

end Polygon.Hexagon.Packet.Spectral.Window

