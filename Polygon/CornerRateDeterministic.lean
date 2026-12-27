import Polygon.CornerRateActive
import Polygon.CornerRateStages

/-! From deterministic comparisons of erosion areas to the full
erosion input. No integrability, expectations, or limiting heat
coefficients occur in the comparison hypotheses. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {N : NormalData K} {n : ℕ}

def firstOrder (K : Body) (ν : Measure ℝ) (H : Set Plane) (s : ℝ) : ℝ :=
  volume.real (erode K.pts s (convexHull ℝ H)) - area K + s * surfaceIntegral ν H

/-- A finite-scale geometric comparison. The upper comparison is
allowed to use different active normals at each scale. The normal
sets need not be nested or measurable in the parameters. -/
structure Comparison (N : NormalData K) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  total : ν.real univ = perimeter K
  C : ℝ
  pos : 0 < C
  active : Set Plane → ℝ → Set ℝ
  approach : ∀ H, IsCompact H → 0 ∈ H → Approaches (active H) N.normalsSet
  small : ∀ H, IsCompact H → 0 ∈ H → ∀ r, 0 ≤ r → H ⊆ closedBall 0 r →
    ∀ s, 0 < s → s*r*C ≤ 1 →
      Covers C (active H s) ∧ 0 ≤ firstOrder K ν H s ∧
        firstOrder K ν H s ≤ s^2 * volume.real (normalOuter (active H s) H)

private lemma outside_bound {u a s r c p z : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hua : u ≤ a) (hs : 0 < s) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hz : ‖z‖ ≤ p*r) (hg : 1 ≤ s*r*c) :
    ‖(u-a+s*z)/s^2‖ ≤ (a*c^2+p*c)*r^2 := by
  have hz' : ‖u-a‖ ≤ a := by
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hua)]
    linarith
  have h := (norm_add_le (u-a) (s*z)).trans (add_le_add hz'
    (show ‖s*z‖ ≤ s*(p*r) by
      rw [norm_mul,Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left hz hs.le))
  rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (by positivity)]
  refine h.trans ?_
  have h₁ : 1 ≤ (s*r*c)^2 := one_le_pow₀ hg
  have h₂ := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ s*(p*r))
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,h₂]

namespace Comparison

variable (D : Comparison N)

def constant : ℝ := D.C^2 * volume.real (closedBall (0:Plane) 1) +
  (area K * D.C^2 + perimeter K * D.C)

lemma bound (L : Law Ω) {ω : Ω} (hc : IsCompact (L.path ω)) {s : ℝ} (hs : 0 < s) :
    ‖deviation L K (fun ω => surfaceIntegral D.ν (L.path ω)) s ω‖ ≤
      D.constant * boxRadius (L.path ω)^2 := by
  haveI := D.finite
  have hC := D.pos
  have ha := area_pos K
  have hp : 0 ≤ perimeter K := measureReal_nonneg
  have h0 := L.origin ω
  have hr := boxRadius_nonneg (L.path ω)
  have hsub := boxRadius_contains hc
  by_cases hsmall : s * boxRadius (L.path ω) * D.C ≤ 1
  · obtain ⟨hcover,hl,hu⟩ := D.small _ hc h0 _ hr hsub _ hs hsmall
    change ‖firstOrder K D.ν (L.path ω) s / s^2‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg hl (sq_nonneg _))]
    apply le_trans _ ((hcover.area hC hc ⟨_,h0⟩ hr hsub).trans
      (mul_le_mul_of_nonneg_right (show D.C^2 * volume.real (closedBall (0:Plane) 1)
        ≤ D.constant from le_add_of_nonneg_right (by positivity)) (sq_nonneg _)))
    rw [div_le_iff₀' (by positivity)]
    exact hu
  obtain ⟨hu,hua⟩ := sample_bounds L K s ω
  exact (outside_bound ha.le hu hua hs hr hp (surface_bound hc h0 D.total hsub)
    (not_le.mp hsmall).le).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) measureReal_nonneg)) (sq_nonneg _))

lemma upper (L : Law Ω) {ω : Ω} (hc : IsCompact (L.path ω))
    (hf : volume (normalOuter N.normalsSet (L.path ω)) ≠ ⊤)
    (b : ℝ) (hb : volume.real (normalOuter N.normalsSet (L.path ω)) < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), deviation L K (fun ω => surfaceIntegral D.ν (L.path ω)) s ω < b := by
  have h0 := L.origin ω
  have hr := boxRadius_nonneg (L.path ω)
  have hs := boxRadius_contains hc
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz := (ht.mul_const (boxRadius (L.path ω))).mul_const D.C
  rw [zero_mul,zero_mul] at hz
  have hu := hz.eventually (gt_mem_nhds zero_lt_one)
  have hsub : ∀ᶠ s in 𝓝[>] (0:ℝ), normalOuter (D.active (L.path ω) s) (L.path ω) ⊆
      closedBall 0 (D.C*boxRadius (L.path ω)) := by
    filter_upwards [self_mem_nhdsWithin,hu] with s (hp : 0 < s) hh
    exact (D.small _ hc h0 _ hr hs s hp hh.le).1.enclosure D.pos hc ⟨_,h0⟩ hr hs
  filter_upwards [self_mem_nhdsWithin,hu,(D.approach _ hc h0).upper hc hf hsub b hb]
    with s (hp : 0 < s) hh hg
  change firstOrder K D.ν (L.path ω) s / s^2 < b
  rw [div_lt_iff₀' (by positivity)]
  exact (D.small _ hc h0 _ hr hs s hp hh.le).2.2.trans_lt
    (mul_lt_mul_of_pos_left hg (by positivity))

def bounds (F : Stages N) (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (D : Comparison N) : Bounds L K where
  length ω := surfaceIntegral D.ν (L.path ω)
  outer ω := volume.real (normalOuter N.normalsSet (L.path ω))
  envelope ω := D.constant * boxRadius (L.path ω)^2
  length_int := by
    haveI := D.finite
    haveI := L.prob
    exact (support_prod D.ν hc (ht.mean hc)).integral_prod_right
  outer_int := F.integrable hc ht
  envelope_int := (boxRadius_sq_integrable (ht.second hc)).const_mul _
  mean := by
    haveI := D.finite
    exact surface_mean hc (ht.mean hc) D.total
  measurable := by
    haveI := D.finite
    haveI := L.prob
    have hi : Integrable (fun ω => surfaceIntegral D.ν (L.path ω)) L.μ :=
      (support_prod D.ν hc (ht.mean hc)).integral_prod_right
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact ((((sample_integrable L K hs).sub (integrable_const _)).add
      (hi.const_mul s)).div_const (s^2)).aestronglyMeasurable
  bound := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact Eventually.of_forall fun ω => D.bound L (hc ω) hs
  upper := by
    have hpos : ∀ᵐ ω ∂L.μ, ∀ i, 0 < support (L.path ω) (F.angle 0 i) :=
      ae_all_iff.mpr fun i => ht.positive hc _
    filter_upwards [hpos] with ω hp
    apply D.upper L (hc ω)
    rw [← F.finite_intersection (hc ω)]
    exact ne_top_of_le_ne_top
      ((F.order 0).area_positive (hc ω) ⟨_,L.origin ω⟩ hp).1
        (measure_mono (iInter_subset _ 0))

end Comparison

def geometry_of_comparison (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (F : ∀ P, Stages (normals P))
    (D : ∀ P, Comparison (normals P))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (hp : ∀ d ∈ Ioo (0:ℝ) π, ProjectionPair L d) : Geometry n K Ω :=
  geometry_of_stages hn hK L normals (fun P => (D P).bounds (F P) hc ht) F hc ht hp
    (fun _ => Eventually.of_forall fun _ => rfl)

end Polygon.CornerRate
