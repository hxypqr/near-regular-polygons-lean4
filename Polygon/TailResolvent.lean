import Polygon.TailScalar

/-! # Heat tails from resolvent traces

The only complex deformation here is that of the trace of the squared
resolvent. The analytic hypothesis no longer involves heat time,
the heat semigroup, spectral derivatives or a residue identity. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real Metric OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}

theorem avoid (hn : 3 ≤ n) (hR : Regular n R) {H : ℝ} (hH : Level R H) :
    ∀ᶠ x in 𝓝 (0:space n), ∀ j, eigen (body hn hR x) j ≠ H := by
  rcases hH with rfl|⟨i,rfl⟩
  · exact Eventually.of_forall fun _ j =>
      ((first_positive _).trans_le (eigen_ordered _ (Nat.zero_le j))).ne'
  have hl : eigen R (gapIndex R i) < gapHeight R i :=
    lt_add_of_pos_right _ (gapRadius_pos R)
  filter_upwards [count hn hR i,(mark_eigen hn hR _).eventually (gt_mem_nhds hl)]
    with x hx hy j
  rcases lt_or_ge j (gapCutoff R i) with hj|hj
  · exact (lt_of_le_of_lt (eigen_ordered _ (Nat.le_of_lt_succ hj)) hy).ne
  · exact ((hx j).mpr hj).ne'

structure Resolvents (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop where
  bounds : ∃ c A : ℝ, 0 < c ∧ ∀ H, Level R H →
    ∃ F : W → Rays, AnalyticOnNhd ℂ F (ball 0 (window c H)) ∧
      (∀ z ∈ ball 0 (window c H), ‖F z‖ ≤ A * (1+H)^2) ∧
      ∀ᶠ x in 𝓝 0, F (J x) = resolvent (body hn hR x) H

theorem Resolvents.contours (h : Resolvents hn hR J) : Contours hn hR J where
  traces := by
    obtain ⟨c,A,hc,hA⟩ := h.bounds
    refine ⟨c,A,hc,fun H hH => ?_⟩
    obtain ⟨F,hF,hb,he⟩ := hA H hH
    refine ⟨F,hF,hb,fun t ht => ?_⟩
    filter_upwards [he,avoid hn hR hH] with x hx hy
    rw [hx,spectral_identity ht hy]

theorem Resolvents.estimates (h : Resolvents hn hR J) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail
