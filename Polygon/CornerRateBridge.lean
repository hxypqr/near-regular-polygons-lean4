import Polygon.CornerRate
import Polygon.CornerRateSchilder

/-! Uniform real-axis bounds obtained from a Brownian motion satisfying
the closed-set upper estimate. The path in the erosion law is the
range of its pinned bridge. -/

noncomputable section
namespace Polygon.CornerRate
open MeasureTheory Set Filter Topology Real ShapeRate Erosion

variable {Ω : Type} [MeasurableSpace Ω] {a C : ℝ} {P : ℝ → Body} {L : Law Ω}

structure Motion (L : Law Ω) where
  W : Ω → BridgePath
  measurable : PathMeasurable W
  upper : SchilderUpper L.μ W
  bridge : ∀ ω, L.path ω = range (pin (W ω))

theorem Motion.bounded (B : Motion L) :
    ∀ᵐ ω ∂L.μ, Bornology.IsBounded (L.path ω) := by
  filter_upwards with ω
  rw [B.bridge]
  exact (isCompact_range (pin (B.W ω)).continuous).isBounded

theorem Motion.upper_bound (B : Motion L) (ha : 0 < a) : DiskUpper L.μ L.path a := by
  rw [funext B.bridge]
  exact disk_upper_of_schilder ha B.W B.measurable B.upper

namespace Model

variable (M : Model L P a C) (B : Motion L)

include B in
theorem bridge_error (ha : 0 < a) {d : ℝ} (hd : 0 < d) (hda : d < a^2) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ‖M.residual t s‖ ≤ A*damp d t :=
  M.error ha (B.upper_bound ha) B.bounded hd hda

include B in
theorem bridge_arc (ha : 0 < a) (ha' : 0.30 < a^2)
    (derivatives : ∀ m : ℕ, ∃ (p : ℕ) (D : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContDiffOn ℝ ((m:WithTop ℕ∞)+1) (M.residual t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (m+1) (M.residual t) (Icc 0 1) s‖ ≤ D*(t⁻¹)^p) :
    ∃ d : ℝ, 0.30 < d ∧ Arc M.residual d := by
  obtain ⟨d,hd,hda⟩ := exists_between ha'
  exact ⟨d,hd,M.arc ha (B.upper_bound ha) B.bounded (by linarith) hda derivatives⟩

include B in
theorem identify_corner (ha : 0 < a) {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hclassical : Tendsto (fun t => heat (P s) t - area (P s)/(4*π*t) +
      perimeter (P s)/(8*sqrt (π*t))) (𝓝[>] (0:ℝ)) (𝓝 u)) :
    M.constant s = u := by
  obtain ⟨d,hd,hda⟩ := exists_between (sq_pos_of_pos ha)
  obtain ⟨A,hA⟩ := M.bridge_error B ha hd hda
  have ht : Tendsto (fun t => M.residual t s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht' := (damp_zero hd).const_mul A
    rw [mul_zero] at ht'
    exact squeeze_zero_norm' (hA.mono (fun _ h => h s hs)) ht'
  have he : u - M.constant s = 0 :=
    tendsto_nhds_unique (hclassical.sub_const (M.constant s)) ht
  exact (sub_eq_zero.mp he).symm

end Model
end Polygon.CornerRate
