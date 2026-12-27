import Polygon.CornerRatePhysical

/-! Bounds in the original coordinates. The comparison variable uses
physical directions, regardless of where the circular labels start. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body} {S : Set ℝ}

structure PhysicalEstimate (K : Body) (S : Set ℝ) extends Surface K where
  C : ℝ
  pos : 0 < C
  active : Set Plane → ℝ → Set ℝ
  approach : ∀ H, IsCompact H → 0 ∈ H → Approaches (active H) S
  small : ∀ H, IsCompact H → 0 ∈ H → ∀ r, 0 ≤ r → H ⊆ closedBall 0 r →
    ∀ s, 0 < s → s*r*C ≤ 1 →
      Covers C (active H s) ∧ 0 ≤ firstOrder K ν H s ∧
        firstOrder K ν H s ≤ s^2 * volume.real (normalOuter (active H s) H)

private lemma far_bound {u a s r c p z : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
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

namespace PhysicalEstimate

variable (D : PhysicalEstimate K S)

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
  exact (far_bound ha.le hu hua hs hr hp (surface_bound hc h0 D.total hsub)
    (not_le.mp hsmall).le).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) measureReal_nonneg)) (sq_nonneg _))

lemma upper (L : Law Ω) {ω : Ω} (hc : IsCompact (L.path ω))
    (hf : volume (normalOuter S (L.path ω)) ≠ ⊤)
    (b : ℝ) (hb : volume.real (normalOuter S (L.path ω)) < b) :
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

def bounds (F : Fans S) (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (D : PhysicalEstimate K S) : Bounds L K where
  length ω := surfaceIntegral D.ν (L.path ω)
  outer ω := volume.real (normalOuter S (L.path ω))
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

end PhysicalEstimate

private lemma retained_filled {H : Set Plane} (hc : IsCompact H) (h0 : 0 ∈ H)
    {s : ℝ} (hs : 0 < s) (hi : (interior (erode K.pts s H)).Nonempty) :
    Retains K H s (contacts K (filled H) s) := by
  obtain ⟨c,h⟩ := hi
  rw [← filled_erode K H s] at h
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  apply Retains.of_intermediate (le_refl s) hc h0
  rw [← filled_erode K H s,contacts_capture (described K) (filled_figure hc h0) hs.le hin hr,
    filled_support hc h0]

def PlanarLaw.physical (P : PlanarLaw)
    (hrc : Recorded (P.measure K.pts (figure_body K)) S) : PhysicalEstimate K S := by
  let c := (body_radii K).choose
  let r := (body_radii K).choose_spec.choose
  let R := (body_radii K).choose_spec.choose_spec.choose
  have h : 0 < r ∧ 0 < R ∧ closedBall c r ⊆ K.pts ∧ K.pts ⊆ ball c R :=
    (body_radii K).choose_spec.choose_spec.choose_spec
  obtain ⟨hr,hR,hin,hout⟩ := h
  let C := max (2*R/r) (2/r)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/r) (le_max_right _ _)
  refine ⟨P.surface K,C,hC,fun H s => saturate (contacts K (filled H) s),?_,?_⟩
  · intro H hc h0
    apply (hrc.minimal).approaches hc h0
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hn := ht.mul_const (boxRadius H)
    rw [zero_mul] at hn
    filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds (half_pos hr))]
      with s (hs : 0 < s) hsmall
    exact retained_filled hc h0 hs (small_erode_inside (boxRadius_contains hc) hr hin hs hsmall.le)
  intro H hc h0 b hb hsub s hs ht
  have hl : s*b ≤ r/2 := by
    have hx := (mul_le_mul_of_nonneg_left (show 2/r ≤ C from le_max_right _ _)
      (mul_nonneg hs.le hb)).trans ht
    field_simp at hx ⊢
    linarith only [hx]
  have hi := small_erode_inside hsub hr hin hs hl
  have hret := retained_filled hc h0 hs hi
  have hV := hret.covers hc h0 hr hR hin hout hs hsub hl
  rw [saturated]
  constructor
  · intro x hx
    obtain ⟨t,htt,hh⟩ := hV.mono (by positivity) (show 2*R/r ≤ C from le_max_left _ _) x hx
    exact ⟨t,⟨_,htt,rfl⟩,hh⟩
  have hH := filled_figure hc h0
  have hz := subset_filled H h0
  obtain ⟨p,hp⟩ := hi
  rw [← filled_erode K H s] at hp
  obtain ⟨a,ha,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨B,hB,hbig⟩ := K.compact.isBounded.subset_ball_lt 0 p
  have hlo := P.areas.lower_bound (described K) hH hz hball ha hbig hB hs
  have hup := P.areas.upper_bound (described K) hH hz hball ha hbig hB hs
  have hlen : surfaceIntegral (P.surface K).ν H = crossArea K.pts (filled H) := by
    rw [← (P.surface K).formula _ hH,surfaceIntegral,surfaceIntegral,filled_support hc h0]
  rw [firstOrder,← hull K.convex,← filled_erode K H s,hlen]
  rw [normalOuter,filled_support hc h0] at hup
  exact ⟨by linarith only [hlo],hup⟩

end Polygon.CornerRate
