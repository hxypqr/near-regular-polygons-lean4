import Polygon.CornerRateRegular

/-! Integrability of the outer polygon's area follows from the
same unweighted closed-set upper estimate. -/

noncomputable section
namespace Polygon.CornerRate
open Set Metric Real MeasureTheory Filter Topology Tangential Erosion ShapeRate

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body} {n : ℕ}

private lemma integrable_via_truncation {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → ℝ}
    (hm : AEStronglyMeasurable F μ) (hp : ∀ ω, 0 ≤ F ω) (I : ℝ)
    (h : ∀ E : Set Ω, MeasurableSet E → Integrable (E.indicator F) μ →
      ‖∫ ω, E.indicator F ω ∂μ‖ ≤ I) : Integrable F μ := by
  let E (k : ℕ) := {ω | hm.mk F ω ≤ k}
  have hE : AECover μ atTop E := by
    refine ⟨Eventually.of_forall ?_,?_⟩
    · intro ω
      exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (hm.mk F ω))
    · intro k
      exact measurableSet_le hm.stronglyMeasurable_mk.measurable measurable_const
  have hi (k : ℕ) : Integrable (Set.indicator (E k) F) μ := by
    apply Integrable.of_bound (hm.indicator (hE.measurableSet k)) (k:ℝ)
    filter_upwards [hm.ae_eq_mk] with ω hω
    by_cases he : ω ∈ E k
    · rw [indicator_of_mem he,Real.norm_of_nonneg (hp _),hω]
      exact he
    rw [indicator_of_notMem he,norm_zero]
    positivity
  refine hE.integrable_of_integral_bounded_of_nonneg_ae I
    (fun k => (integrable_indicator_iff (hE.measurableSet k)).mp (hi k))
    (Eventually.of_forall hp) (Eventually.of_forall ?_)
  intro k
  rw [← integral_indicator (hE.measurableSet k)]
  exact (le_norm_self _).trans (h _ (hE.measurableSet k) (hi k))

theorem Motion.quadratic_integrable (B : Motion L) (Y : Ω → ℝ)
    (hm : AEStronglyMeasurable Y L.μ) (hp : ∀ ω, 0 ≤ Y ω)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ ω r, 0 ≤ r → L.path ω ⊆ closedBall 0 r →
      Y ω ≤ C*r^2) : Integrable Y L.μ := by
  haveI := L.prob
  have hw := (B.upper_bound zero_lt_one).weighted B.bounded zero_lt_one
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  obtain ⟨t,ht,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and hw).exists
  let D := C / (2*t)
  have hD : 0 ≤ D := div_nonneg hC (by positivity)
  let F (ω : Ω) := max (Y ω - D) 0
  have hF (ω) : 0 ≤ F ω := le_max_right _ _
  have hM : AEStronglyMeasurable F L.μ :=
    (hm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  have hball (ω : Ω) (c : Plane) (r : ℝ) (hr : 0 ≤ r) (hs : L.path ω ⊆ closedBall c r) :
      Y ω ≤ D*(2*sqrt (2*t)*r)^2 := by
    have h₀ : dist c 0 ≤ r := by
      rw [dist_comm]
      exact mem_closedBall.mp (hs (L.origin ω))
    have hsub : L.path ω ⊆ closedBall 0 (2*r) :=
      hs.trans (closedBall_subset_closedBall' (by linarith))
    refine (hbound ω (2*r) (by positivity) hsub).trans_eq ?_
    rw [mul_pow (2*sqrt (2*t)),mul_pow (2:ℝ) (sqrt _),sq_sqrt (by positivity)]
    unfold D
    field_simp
  have hi : Integrable F L.μ := by
    refine integrable_via_truncation hM hF (4*(D*(1+1^2))*damp (1/2) t) ?_
    intro E _ hE
    apply hh _ D hD hE
    filter_upwards with ω
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he]
      constructor
      · rintro ⟨c,r,hr,hs,hfit⟩
        have hle : Y ω ≤ D := by
          have he := pow_le_pow_left₀ (by positivity) hfit.le 2
          rw [one_pow] at he
          exact (hball ω c r hr hs).trans (mul_le_of_le_one_right hD he)
        exact max_eq_right (sub_nonpos.mpr hle)
      · intro c r hr hs
        rw [Real.norm_of_nonneg (hF ω)]
        exact (max_le (sub_le_self _ hD) (hp ω)).trans
          ((hball ω c r hr hs).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD))
    rw [indicator_of_notMem he]
    exact ⟨fun _ => rfl,fun _ _ _ _ => by rw [norm_zero]; positivity⟩
  refine (hi.add (integrable_const D)).mono' hm ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (hp ω)]
  exact sub_le_iff_le_add.mp (le_max_left (Y ω-D) 0)

theorem outer_integrable (hn : 3 ≤ n) (hK : Regular n K)
    (B : Motion L) (hm : ProjectionMean L) :
    Integrable (fun ω => volume.real (outer n (L.path ω))) L.μ := by
  have ht (θ : ℝ) : AEMeasurable (fun ω => support (L.path ω) θ) L.μ :=
    (hm.integrable θ).aemeasurable
  have h0 (ω) : (L.path ω).Nonempty := ⟨_,L.origin ω⟩
  have hmeas : AEMeasurable (fun ω => volume.real (outer n (L.path ω))) L.μ := by
    simp_rw [fun ω => outer_area_formula hn (B.compact ω) (h0 ω)]
    unfold areaForm width edgeWidth edgeOffset
    fun_prop
  exact B.quadratic_integrable _ hmeas.aestronglyMeasurable (fun _ => measureReal_nonneg)
    (area K/(apothem n)^2) (div_nonneg (area_pos K).le (sq_nonneg _))
    (fun ω _ hr hs => outer_area hn hK (B.compact ω) (h0 ω) hr hs)

/-- The regular heat remainder from the diagonal bridge representation,
Schilder's closed-set upper estimate and the mean of one-dimensional
bridge maxima. No geometric input or additional moment is needed. -/
theorem regular_bridge_trace (hn : 3 ≤ n) (hK : Regular n K) (B : Motion L)
    (hm : ProjectionMean L) {d : ℝ} (hd : 0 < d) (hda : d < (regularCut n)^2) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖heat K t - area K/(4*π*t) + perimeter K/(8*sqrt (π*t)) -
        (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ)/(2*π)‖ ≤ A*damp d t :=
  regular_trace hn hK B hm (outer_integrable hn hK B hm) hd hda

end Polygon.CornerRate
