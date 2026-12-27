import Polygon.CornerRateBounds

/-! Directional support moments from the one-sided bridge maximum.
Measurability follows from the survival events already in Erosion.Law.
The tail identity suffices for both the mean and the second moment. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Real Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}

private lemma cap_interior {θ t : ℝ} {m : ℕ} {x : Plane}
    (hx : x ∈ ball 0 ((m:ℝ)+1)) (hf : face θ x < t) :
    x ∈ interior (closedBall (0:Plane) ((m:ℝ)+1) ∩ {p | face θ p ≤ t}) := by
  rw [interior_inter]
  exact ⟨interior_maximal ball_subset_closedBall isOpen_ball hx,
    interior_maximal (show {p | face θ p < t} ⊆ {p | face θ p ≤ t} from
      fun y h => show face θ y ≤ t from (show face θ y < t from h).le)
      (isOpen_lt (face θ).continuous_of_finiteDimensional continuous_const) hf⟩

private def cap (θ t : ℝ) (ht : 0 < t) (m : ℕ) : Body where
  pts := closedBall (0:Plane) ((m:ℝ)+1) ∩ {p | face θ p ≤ t}
  compact := (isCompact_closedBall _ _).inter_right
    (isClosed_le (face θ).continuous_of_finiteDimensional continuous_const)
  convex := (convex_closedBall _ _).inter (convex_halfSpace_le (face θ).isLinear t)
  inside := ⟨0,cap_interior (mem_ball_self (by positivity)) (by simpa using ht)⟩

/-- Only bounded convex sets occur in the survival events. To test a
strict support inequality we use successively larger truncations of a
half-plane and dilate the path by factors decreasing to one. -/
lemma support_measurable (hc : ∀ ω, IsCompact (L.path ω)) (θ : ℝ) :
    Measurable (fun ω => support (L.path ω) θ) := by
  apply measurable_of_Iio
  intro t
  by_cases ht : 0 < t
  · let E := fun i m => (fun ω : Ω => ((0:Plane),ω)) ⁻¹'
      event (cap θ t ht m) (1+step i) L.path
    have he : (fun ω => support (L.path ω) θ) ⁻¹' Iio t = ⋃ i, ⋃ m, E i m := by
      ext ω
      obtain ⟨y,hy,hmax,hub⟩ := support_max (hc ω) ⟨_,L.origin ω⟩ θ
      simp only [mem_preimage,mem_Iio,mem_iUnion]
      constructor
      · intro hw
        have hlim := (step_lim.const_add 1).mul_const (support (L.path ω) θ)
        rw [add_zero,one_mul] at hlim
        obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds hw)).exists
        let s := 1 + step i
        have hs : 0 < s := add_pos zero_lt_one (step_pos i)
        obtain ⟨r,hr⟩ := ((hc ω).image (show Continuous (fun x : Plane => s • x) by fun_prop)).isBounded.subset_ball 0
        obtain ⟨m,hm⟩ := exists_nat_gt r
        refine ⟨i,m,?_⟩
        intro x hx
        rw [zero_add]
        apply cap_interior
        · exact ball_subset_ball (by linarith : r ≤ (m:ℝ)+1) (hr ⟨x,hx,rfl⟩)
        · rw [map_smul,smul_eq_mul]
          exact (mul_le_mul_of_nonneg_left (hub x hx) hs.le).trans_lt hi
      · rintro ⟨i,m,hi⟩
        have h : face θ (0 + (1+step i) • y) ≤ t := (interior_subset (hi y hy)).2
        rw [zero_add,map_smul,smul_eq_mul,hmax] at h
        by_contra! hw
        exact h.not_gt (hw.trans_lt (lt_mul_of_one_lt_left (ht.trans_le hw)
          (lt_add_of_pos_right 1 (step_pos i))))
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m =>
      (L.measurable _ _ (add_pos zero_lt_one (step_pos i))).preimage
        (measurable_const.prodMk measurable_id)
  have hempty : (fun ω => support (L.path ω) θ) ⁻¹' Iio t = ∅ := by
    exact eq_empty_of_forall_notMem fun ω h =>
      ht ((support_nonneg_of_origin (hc ω) (L.origin ω) θ).trans_lt h)
  rw [hempty]
  exact MeasurableSet.empty

def ProjectionTail (L : Law Ω) : Prop :=
  ∀ θ t : ℝ, 0 < t → L.μ.real {ω | t < support (L.path ω) θ} = exp (-2*t^2)

private lemma tail_integral {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hm : Measurable f) (hn : ∀ ω, 0 ≤ f ω) {G : ℝ → ℝ}
    (hc : Continuous G) (hp : ∀ x, 0 ≤ G x)
    (h : ∀ t, 0 < t → μ.real {ω | t < f ω} = G t) :
    (∫ ω, f ω ∂μ) = ∫ t in Ioi (0:ℝ), G t := by
  have hnn : 0 ≤ᵐ[μ] f := Eventually.of_forall hn
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt μ hnn hm.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hc.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [← h t ht,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma ProjectionTail.mean (h : ProjectionTail L) (hc : ∀ ω, IsCompact (L.path ω)) :
    ProjectionMean L := by
  haveI := L.prob
  intro θ
  rw [tail_integral (support_measurable hc θ)
    (fun ω => support_nonneg_of_origin (hc ω) (L.origin ω) θ)
    (G:=fun t => exp (-2*t^2)) (by fun_prop) (fun _ => (exp_pos _).le) (h θ),
    integral_gaussian_Ioi]
  have h₁ := sqrt_nonneg (π/2)
  have h₂ := sqrt_nonneg (π/8)
  nlinarith only [h₁,h₂,sq_sqrt (by positivity : 0 ≤ π/2),
    sq_sqrt (by positivity : 0 ≤ π/8)]

lemma ProjectionTail.second (h : ProjectionTail L) (hc : ∀ ω, IsCompact (L.path ω)) :
    ProjectionSecond L := by
  haveI := L.prob
  intro θ
  have H (t : ℝ) (ht : 0 < t) :
      L.μ.real {ω | t < support (L.path ω) θ ^ 2} = exp (-2*t) := by
    have he : {ω | t < support (L.path ω) θ ^ 2} =
        {ω | sqrt t < support (L.path ω) θ} := by
      ext ω
      simp only [mem_setOf_eq]
      have hh := support_nonneg_of_origin (hc ω) (L.origin ω) θ
      have hs := sqrt_nonneg t
      have he := sq_sqrt ht.le
      constructor <;> intro hw <;> nlinarith
    rw [he,h θ (sqrt t) (sqrt_pos_of_pos ht),sq_sqrt ht.le]
  rw [tail_integral ((support_measurable hc θ).pow_const 2) (fun _ => sq_nonneg _)
      (G:=fun t => exp (-2*t)) (by fun_prop) (fun _ => (exp_pos _).le) H,
    integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  norm_num

end Polygon.CornerRate
