import Polygon.OrbitHexWaveRegionImages

/-! Passing an exact spatial intertwining identity for cosine waves
through the time filter, and the one-wall time-window formula. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Filter Set Tail Transfer Tangential

variable {S Q : Region} {m n : FilterMask} {c d : Plane} {r δ θ b : ℝ}

lemma window_map (hm : m.InBall c r) (hn : n.InBall d r)
    (hr : 0 < r) {v w : Ambient} (P : Operators Ambient)
    (eq : ∀ t : ℝ, S.wave m t v = P (Q.wave n t w))
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    S.window m hD h δ t v = P (Q.window n hD h δ t w) := by
  have hi : Integrable (fun τ => signal hD τ • Q.wave n (t + 2*π*h*τ) w) := by
    refine ((signal hD).integrable.norm.mul_const (2 * ‖w‖)).mono' ?_ ?_
    · exact ((signal hD).continuous.smul ((Q.wave_strong hn hr w).comp
        (show Continuous (fun τ => t + 2*π*h*τ) by fun_prop))).aestronglyMeasurable
    · exact ae_of_all _ fun τ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (Q.wave_bound hn hr _ w) (norm_nonneg _)
  rw [S.window_formula hm hr hd hD,Q.window_formula hn hr hd hD,
    ← P.integral_comp_comm hi.integrableOn]
  apply integral_congr_ae
  filter_upwards with τ
  rw [eq,map_smul]

theorem window_images (hs : interior S.pts = {z | face θ z < b})
    (hm : m.InBall c r) (hr : 0 < r) (hd : 0 < δ)
    {D : Cutoff} (hD : Away D) (h t : ℝ) :
    S.window m hD h δ t =
      (S.oddPart (reflect θ b)).comp (free.window (S.trim m) hD h δ t) := by
  apply ContinuousLinearMap.ext
  intro v
  exact window_map hm (S.trim_in hm) hr _ (wave_images hs hm hr v) hd hD h t

end Polygon.Hexagon.Packet.Spectral.Region
