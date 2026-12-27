import Polygon.CornerRateKernelBrownian

/-! Continuity of the killed kernel at endpoint pairs for which closed
and open survival differ only by a null event. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

def closedSurvives (K : Body) (t : ℝ) (x y : Plane) : Set Construction.Pair :=
  {p | ∀ u : Motion.Time,
    x + u.val • (y - x) + √(2*t) • pin (planar p) u ∈ K.pts}

private lemma continuous_trajectory (t : ℝ) :
    Continuous (fun q : ((Plane × Plane) × Construction.Pair) × Motion.Time =>
      q.1.1.1 + q.2.val • (q.1.1.2 - q.1.1.1) + √(2*t) • pin (planar q.1.2) q.2) := by
  have hp : Continuous (fun q : ((Plane × Plane) × Construction.Pair) × Motion.Time =>
      pin (planar q.1.2)) :=
    continuous_pin.comp (planar.continuous.comp (continuous_snd.comp continuous_fst))
  fun_prop

theorem open_survives (K : Body) (t : ℝ) :
    IsOpen {z : (Plane × Plane) × Construction.Pair | z.2 ∈ survives K t z.1.1 z.1.2} := by
  let S := {q : ((Plane × Plane) × Construction.Pair) × Motion.Time |
    q.1.1.1 + q.2.val • (q.1.1.2 - q.1.1.1) + √(2*t) • pin (planar q.1.2) q.2 ∉
      interior K.pts}
  have hS : IsClosed S := isOpen_interior.isClosed_compl.preimage (continuous_trajectory t)
  have he : {z : (Plane × Plane) × Construction.Pair | z.2 ∈ survives K t z.1.1 z.1.2}ᶜ =
      Prod.fst '' S := by
    ext z
    constructor
    · intro h
      simp only [mem_compl_iff, mem_setOf_eq, survives, not_forall] at h
      obtain ⟨u, hu⟩ := h
      exact ⟨(z, u), hu, rfl⟩
    rintro ⟨⟨z, u⟩, hu, rfl⟩ h
    exact hu (h u)
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_fst_of_compactSpace _ hS

theorem closed_survives (K : Body) (t : ℝ) :
    IsClosed {z : (Plane × Plane) × Construction.Pair | z.2 ∈ closedSurvives K t z.1.1 z.1.2} := by
  simp only [closedSurvives, mem_setOf_eq]
  rw [setOf_forall]
  apply isClosed_iInter
  intro u
  have hc : Continuous (fun z : (Plane × Plane) × Construction.Pair => (z, u)) :=
    continuous_id.prodMk continuous_const
  exact K.compact.isClosed.preimage ((continuous_trajectory t).comp hc)

/-- Away from paths touching the boundary, the survival indicator at any
fixed path is locally constant in the two endpoints. -/
theorem regular (K : Body) {t : ℝ} (ht : 0 < t) {x y : Plane}
    (h : ∀ᵐ p ∂Construction.standard, p ∈ closedSurvives K t x y → p ∈ survives K t x y) :
    ContinuousAt (Function.uncurry (killed K t)) (x, y) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let E := fun z : Plane × Plane => survives K t z.1 z.2
  let f := fun z : Plane × Plane => (E z).indicator (1 : Construction.Pair → ℝ)
  have hm (z : Plane × Plane) : MeasurableSet (E z) :=
    ((open_survives K t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => (z, p))).measurableSet
  have hi : ∀ᶠ z in 𝓝 (x, y), AEStronglyMeasurable (f z) standard :=
    Eventually.of_forall fun z => aestronglyMeasurable_const.indicator (hm z)
  have hb : ∀ᶠ z in 𝓝 (x, y), ∀ᵐ p ∂standard, ‖f z p‖ ≤ (1 : ℝ) := by
    filter_upwards with z
    filter_upwards with p
    by_cases hp : p ∈ E z <;> simp [f, hp]
  have hl : ∀ᵐ p ∂standard, Tendsto (fun z => f z p) (𝓝 (x, y)) (𝓝 (f (x, y) p)) := by
    filter_upwards [h] with p hp
    have hc : Continuous (fun z : Plane × Plane => (z, p)) := continuous_id.prodMk continuous_const
    apply tendsto_const_nhds.congr'
    by_cases hs : p ∈ E (x, y)
    · have he : ∀ᶠ z in 𝓝 (x, y), p ∈ E z :=
        ((open_survives K t).preimage hc).mem_nhds hs
      filter_upwards [he] with z hz
      exact (indicator_of_mem hs _).trans (indicator_of_mem hz _).symm
    have he : ∀ᶠ z in 𝓝 (x, y), p ∉ closedSurvives K t z.1 z.2 :=
      ((closed_survives K t).isOpen_compl.preimage hc).mem_nhds (fun h' => hs (hp h'))
    filter_upwards [he] with z hz
    have hn : p ∉ E z := fun h' => hz fun u => interior_subset (h' u)
    exact (indicator_of_notMem hs _).trans (indicator_of_notMem hn _).symm
  have hc := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    hi hb (integrable_const _) hl
  have he (z : Plane × Plane) : (∫ p, f z p ∂standard) = standard.real (E z) :=
    integral_indicator_one (hm z)
  simp_rw [he] at hc
  have hd : ContinuousAt (fun z : Plane × Plane => exp (-(dist z.1 z.2)^2 / (4*t)) /
      (4*π*t)) (x, y) := by
    apply ContinuousAt.div
    · fun_prop
    · exact continuousAt_const
    · positivity
  exact hd.mul hc

end Polygon.CornerRate.Kernel

