import Polygon.CornerRateKernelSandwich

/-! The killed kernel has initial mass one at each interior point. More
generally it recovers bounded measurable data at every such point of
continuity. Translate and dilate first, so the Gaussian envelope stays
independent of time. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

lemma measurable_survival (K : Body) (t : ℝ) :
    Measurable (fun z : Plane × Plane => standard.real (survives K t z.1 z.2)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  exact (measurable_measure_prodMk_left (ν := standard)
    (open_survives K t).measurableSet).ennreal_toReal

lemma measurable_pair (K : Body) (t : ℝ) :
    Measurable (Function.uncurry (killed K t)) := by
  exact (show Continuous (fun z : Plane × Plane =>
    exp (-(dist z.1 z.2)^2/(4*t)) / (4*π*t)) by fun_prop).measurable.mul
      (measurable_survival K t)

theorem measurable_row (K : Body) (t : ℝ) (x : Plane) : Measurable (killed K t x) := by
  have hc : Measurable (fun y : Plane => (x, y)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def, Function.uncurry] using (measurable_pair K t).comp hc

/-- The whole pinned path converges into any fixed neighborhood of its
starting point, by compactness of the time interval. -/
lemma survives_eventually (K : Body) {x : Plane} (hx : x ∈ interior K.pts)
    (z : Plane) (p : Construction.Pair) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p ∈ survives K t x (x + √(4*t) • z) := by
  let S := {q : ℝ × Motion.Time |
    x + q.2.val • ((x + √(4*q.1) • z) - x) + √(2*q.1) • pin (planar p) q.2 ∉
      interior K.pts}
  have hc : Continuous (fun q : ℝ × Motion.Time =>
      x + q.2.val • ((x + √(4*q.1) • z) - x) + √(2*q.1) • pin (planar p) q.2) := by
    fun_prop
  have hS : IsClosed S := isOpen_interior.isClosed_compl.preimage hc
  have ho : IsOpen (Prod.fst '' S)ᶜ := (isClosedMap_fst_of_compactSpace _ hS).isOpen_compl
  have hz : (0 : ℝ) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨t, u⟩, hu, he⟩
    change t = 0 at he
    subst t
    simp [S, hx] at hu
  filter_upwards [ho.mem_nhds hz] with t ht
  intro u
  exact by_contra fun hu => ht ⟨(t, u), hu, rfl⟩

theorem survival_limit (K : Body) {x : Plane} (hx : x ∈ interior K.pts) (z : Plane) :
    Tendsto (fun t => standard.real (survives K t x (x + √(4*t) • z)))
      (𝓝 (0 : ℝ)) (𝓝 1) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let E := fun t : ℝ => survives K t x (x + √(4*t) • z)
  let f := fun t : ℝ => (E t).indicator (1 : Construction.Pair → ℝ)
  have hm (t : ℝ) : MeasurableSet (E t) :=
    ((open_survives K t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((x, x + √(4*t) • z), p))).measurableSet
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (f t) standard :=
    Eventually.of_forall fun t => aestronglyMeasurable_const.indicator (hm t)
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᵐ p ∂standard, ‖f t p‖ ≤ (1 : ℝ) := by
    filter_upwards with t
    filter_upwards with p
    by_cases hp : p ∈ E t <;> simp [f, hp]
  have hl : ∀ᵐ p ∂standard, Tendsto (fun t => f t p) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [survives_eventually K hx z p] with t ht
    exact (indicator_of_mem (show p ∈ E t from ht) (1 : Construction.Pair → ℝ)).symm
  have hc := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    hi hb (integrable_const _) hl
  have he (t : ℝ) : (∫ p, f t p ∂standard) = standard.real (E t) :=
    integral_indicator_one (hm t)
  simpa only [he, integral_const, probReal_univ, one_smul] using hc

private lemma gaussian_integral : (∫ z : Plane, exp (-(‖z‖^2)) / π) = 1 := by
  rw [integral_div]
  have h : (∫ z : Plane, exp (-(‖z‖^2))) = π := by
    simpa [Plane, finrank_euclideanSpace] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) zero_lt_one)
  rw [h, div_self pi_pos.ne']

/-- Brownian scaling removes time from the free Gaussian density. -/
lemma rescaled_integral (K : Body) {t : ℝ} (ht : 0 < t) (x : Plane) (g : Plane → ℝ) :
    (∫ y, killed K t x y * g y) =
      ∫ z : Plane, exp (-(‖z‖^2)) / π *
        standard.real (survives K t x (x + √(4*t) • z)) * g (x + √(4*t) • z) := by
  let F := fun y => killed K t x y * g y
  have h₁ : 0 < 4*t := by positivity
  have h₂ : 0 < √(4*t) := by positivity
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun y => F (x + y)) √(4*t) (hR := h₂.le)
  simp only [Plane, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, sq_sqrt h₁.le,
    integral_add_left_eq_self] at he
  calc
    _ = 4*t * ∫ z : Plane, F (x + √(4*t) • z) := by
      rw [he, mul_inv_cancel_left₀ h₁.ne']
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have hd : dist x (x + √(4*t) • z) = √(4*t) * ‖z‖ := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg h₂.le]
      have hx : -(dist x (x + √(4*t) • z))^2 / (4*t) = -(‖z‖^2) := by
        rw [hd, mul_pow, sq_sqrt h₁.le]
        field_simp
      dsimp only [F, killed]
      rw [hx]
      field_simp

set_option maxHeartbeats 440000 in
/-- Initial data are recovered pointwise at interior points of continuity. -/
theorem initial_limit (K : Body) {x : Plane} (hx : x ∈ interior K.pts)
    {g : Plane → ℝ} (hm : Measurable g) (hc : ContinuousAt g x)
    {B : ℝ} (hb : ∀ y, ‖g y‖ ≤ B) :
    Tendsto (fun t => ∫ y, killed K t x y * g y) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let G : Plane → ℝ := fun z => exp (-(‖z‖^2)) / π
  let Y : ℝ → Plane → Plane := fun t z => x + √(4*t) • z
  let F := fun (t : ℝ) (z : Plane) =>
    G z * standard.real (survives K t x (Y t z)) * g (Y t z)
  have hG (z : Plane) : 0 ≤ G z := by unfold G; positivity
  have hgi : Integrable G volume := by
    by_contra h
    exact one_ne_zero (gaussian_integral.symm.trans (integral_undef h))
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) volume := by
    filter_upwards with t
    have hY : Continuous (Y t) := by unfold Y; fun_prop
    have h' : Measurable (fun z => (x, Y t z)) := measurable_const.prodMk hY.measurable
    have hs : Measurable (fun z => standard.real (survives K t x (Y t z))) := by
      simpa only [Function.comp_def] using (measurable_survival K t).comp h'
    have hgc : Continuous G := by unfold G; fun_prop
    exact ((hgc.measurable.mul hs).mul (hm.comp hY.measurable)).aestronglyMeasurable
  have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂volume, ‖F t z‖ ≤ G z * B := by
    filter_upwards with t
    filter_upwards with z
    have hs : standard.real (survives K t x (Y t z)) ≤ 1 := by simp
    dsimp only [F]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hG z),
      Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul (mul_le_of_le_one_right (hG z) hs)
      (hb _) (norm_nonneg _) (hG z)
  have hl : ∀ᵐ z ∂volume, Tendsto (fun t => F t z) (𝓝[>] (0 : ℝ)) (𝓝 (G z * g x)) := by
    filter_upwards with z
    have hy : Tendsto (fun t => Y t z) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hyc : Continuous (fun t => Y t z) := by unfold Y; fun_prop
      simpa [Y] using hyc.tendsto 0
    have hs := (survival_limit K hx z).const_mul (G z)
    rw [mul_one] at hs
    exact (hs.mul (hc.tendsto.comp hy)).mono_left nhdsWithin_le_nhds
  have H := tendsto_integral_filter_of_dominated_convergence
    (fun z => G z * B) hi hdom (hgi.mul_const B) hl
  rw [integral_mul_const, show (∫ z, G z) = 1 from gaussian_integral, one_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (rescaled_integral K ht x g).symm

theorem mass_limit (K : Body) {x : Plane} (hx : x ∈ interior K.pts) :
    Tendsto (fun t => ∫ y, killed K t x y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [mul_one] using
    initial_limit K hx (g := fun _ => 1) measurable_const continuousAt_const
      (B := 1) (fun _ => by simp)

end Polygon.CornerRate.Kernel

