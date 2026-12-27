import Polygon.CornerRateEssential

/-! Construction of the deterministic comparisons from a first
variation and an intermediate supporting polygon. The inradius and
outradius of the body control the normals. No uniform approximation
or width hypotheses on active sets are needed. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {N : NormalData K} {n : ℕ} {H : Set Plane} {s r : ℝ} {c : Plane}

lemma small_erode_inside {b : ℝ} (hsub : H ⊆ closedBall 0 b) (hr : 0 < r)
    (hin : closedBall c r ⊆ K.pts) (hs : 0 < s) (hl : s * b ≤ r/2) :
    (interior (erode K.pts s H)).Nonempty := by
  refine ⟨c,interior_maximal (show ball c (r/2) ⊆ erode K.pts s H from ?_) isOpen_ball
    (mem_ball_self (half_pos hr))⟩
  intro x hx y hy
  have hxy := mem_closedBall.mp (hsub hy)
  rw [dist_zero_right] at hxy
  apply hin
  rw [mem_closedBall]
  refine (dist_triangle _ x _).trans ?_
  rw [show dist (x+s • y) x = ‖s • y‖ by rw [dist_eq_norm,add_sub_cancel_left]]
  rw [norm_smul,Real.norm_of_nonneg hs.le]
  linarith only [mem_ball.mp hx,mul_le_mul_of_nonneg_left hxy hs.le,hl]

/-- The remaining deterministic data are a measure for the first
variation and a second-order comparison with an intermediate
erosion. These are only needed before loss of interior. -/
structure Variation (N : NormalData K) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  total : ν.real univ = perimeter K
  minimal : Essential K N.normalsSet
  compare : ∀ H, IsCompact H → 0 ∈ H → ∀ s, 0 < s →
    (interior (erode K.pts s H)).Nonempty →
    0 ≤ firstOrder K ν H s ∧ ∃ u ∈ Icc (0:ℝ) s, ∃ T : Set ℝ,
      erode K.pts u H =
        {x | ∀ t ∈ T, face t x ≤ support K.pts t - u * support H t} ∧
      firstOrder K ν H s ≤ s^2 * volume.real (normalOuter T H)

namespace Variation

variable (V : Variation N)

lemma select (H : Set Plane) (s : ℝ) : ∃ T : Set ℝ,
    IsCompact H → 0 ∈ H → 0 < s → (interior (erode K.pts s H)).Nonempty →
    Retains K H s T ∧ 0 ≤ firstOrder K V.ν H s ∧
      firstOrder K V.ν H s ≤ s^2 * volume.real (normalOuter T H) := by
  by_cases h : IsCompact H ∧ 0 ∈ H ∧ 0 < s ∧ (interior (erode K.pts s H)).Nonempty
  · obtain ⟨hc,h0,hs,hi⟩ := h
    obtain ⟨hl,u,hu,T,he,hb⟩ := V.compare H hc h0 s hs hi
    exact ⟨T,fun _ _ _ _ => ⟨Retains.of_intermediate hu.2 hc h0 he,hl,hb⟩⟩
  exact ⟨∅,fun hc h0 hs hi => (h ⟨hc,h0,hs,hi⟩).elim⟩

def active (H : Set Plane) (s : ℝ) := (V.select H s).choose

lemma approximates (hc : IsCompact H) (h0 : 0 ∈ H) :
    Approaches (fun s => saturate (V.active H s)) N.normalsSet := by
  apply V.minimal.approaches hc h0
  obtain ⟨c,r,_,hr,_,hin,_⟩ := body_radii K
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := ht.mul_const (boxRadius H)
  rw [zero_mul] at hn
  filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds (half_pos hr))]
    with s (hs : 0 < s) hsmall
  exact ((V.select H s).choose_spec hc h0 hs (small_erode_inside (boxRadius_contains hc) hr hin hs hsmall.le)).1

def comparison (V : Variation N) : Comparison N := by
  let c := (body_radii K).choose
  let r := (body_radii K).choose_spec.choose
  let R := (body_radii K).choose_spec.choose_spec.choose
  have h : 0 < r ∧ 0 < R ∧ closedBall c r ⊆ K.pts ∧ K.pts ⊆ ball c R :=
    (body_radii K).choose_spec.choose_spec.choose_spec
  obtain ⟨hr,hR,hin,hout⟩ := h
  let C := max (2*R/r) (2/r)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/r) (le_max_right _ _)
  refine ⟨V.ν,V.finite,V.total,C,hC,fun H s => saturate (V.active H s),
    fun _ hc h0 => V.approximates hc h0,?_⟩
  intro H hc h0 b hb hsub s hs ht
  have hl : s*b ≤ r/2 := by
    have hx := (mul_le_mul_of_nonneg_left (show 2/r ≤ C from le_max_right _ _)
      (mul_nonneg hs.le hb)).trans ht
    field_simp at hx ⊢
    linarith only [hx]
  have hi := small_erode_inside hsub hr hin hs hl
  obtain ⟨hret,hnn,hup⟩ := (V.select H s).choose_spec hc h0 hs hi
  rw [saturated]
  refine ⟨?_,hnn,hup⟩
  have hV := hret.covers hc h0 hr hR hin hout hs hsub hl
  intro x hx
  obtain ⟨t,htt,hh⟩ := hV.mono (by positivity) (show 2*R/r ≤ C from le_max_left _ _) x hx
  exact ⟨t,⟨_,htt,rfl⟩,hh⟩

end Variation

def geometry_of_variation (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (F : ∀ P, Stages (normals P))
    (V : ∀ P, Variation (normals P))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (h : ClassicalPolygon) : Geometry n K Ω :=
  calibrated_geometry hn hK L normals F (fun P => (V P).comparison) hc ht h

end Polygon.CornerRate
