import Polygon.CornerRateKernelMass

/-! Time continuity at fixed endpoints. Split Brownian motion at its
midpoint into an independent Gaussian vector and a remainder path. After
pinning, the coefficient of the vector is positive at every interior time.
Thus a path can touch the boundary without crossing it only on the
frontier of a convex set of possible midpoint values in the plane. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical ProbabilityTheory
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Motion

private def middle : Motion.Time := ⟨1/2, by constructor <;> norm_num⟩

private def line : Plane →L[ℝ] BridgePath where
  toFun v := ⟨fun u => (2 * (min u middle).val) • v, by fun_prop⟩
  map_add' v w := by ext u : 1; exact smul_add _ _ _
  map_smul' c v := by ext u : 1; exact smul_comm _ _ _
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : Plane × Motion.Time => (2 * (min q.2 middle).val) • q.1)
    fun_prop

private def residual : BridgePath →L[ℝ] BridgePath :=
  ContinuousLinearMap.id ℝ BridgePath - line.comp (evalAt middle)

lemma covariance_raw (A : BridgePath →L[ℝ] ℝ) (v : Plane) (b : Motion.Time) :
    cov[A ∘ planar, (fun p => ⟪v,planar p b⟫); standard] =
      A (past b (terminalLine v)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let Y := fun p => ⟪v,planar p b⟫
  have hy : MemLp Y 2 standard :=
    (standard_raw.gaussian.map ((InnerProductSpace.toDual ℝ Plane v).comp (evalAt b))).memLp_two
  have hi : Integrable (Y • (⇑planar)) standard := memLp_one_iff_integrable.mp
    (standard_raw.gaussian.memLp_two.smul hy)
  have he : (∫ p, (Y • (⇑planar)) p ∂standard) = past b (terminalLine v) := by
    ext u : 1
    change evalAt u (∫ p, (Y • (⇑planar)) p ∂standard) = _
    rw [← (evalAt u).integral_comp_comm hi]
    exact standard_raw.second v b u
  change cov[A ∘ planar,Y; standard] = _
  rw [covariance_eq_sub (standard_raw.gaussian.map A).memLp_two hy,
    show (∫ p, Y p ∂standard) = 0 from standard_raw.centered v b,mul_zero,sub_zero,
    ← he,← A.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with p
  change A (planar p) * Y p = A (Y p • planar p)
  rw [map_smul,smul_eq_mul,mul_comm]

private lemma independent :
    IndepFun (residual ∘ planar) (evalAt middle ∘ planar) standard := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  apply HasGaussianLaw.indepFun_of_covariance_strongDual
  · exact standard_raw.gaussian.map (residual.prod (evalAt middle))
  intro A F
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective F
  have he : residual (past middle (terminalLine v)) = 0 := by
    ext u : 1
    change (min u middle).val • v -
      (2 * (min u middle).val) • ((min middle middle).val • v) = 0
    rw [min_self, smul_smul, show middle.val = (1:ℝ)/2 from rfl]
    module
  have h := covariance_raw (A.comp residual) v middle
  rw [ContinuousLinearMap.comp_apply, he, map_zero] at h
  exact h

private lemma scalar_law (u : Motion.Time) :
    standardReal.map (fun γ => γ u) = gaussianReal 0 u.val.toNNReal := by
  haveI := standardReal_spec.gaussian
  have hg : HasGaussianLaw (fun γ : RPath => γ u) standardReal :=
    (IsGaussian.hasGaussianLaw_id (μ := standardReal)).map (ContinuousMap.evalCLM ℝ u)
  have hv : Var[(fun γ : RPath => γ u); standardReal] = u.val := by
    rw [← covariance_self hg.aemeasurable, covariance_eq_sub hg.memLp_two hg.memLp_two,
      standardReal_spec.centered, zero_mul, sub_zero]
    exact (standardReal_spec.product u u).trans (by rw [min_self])
  rw [hg.map_eq_gaussianReal, standardReal_spec.centered, hv]

def makePlane : ℝ × ℝ → Plane :=
  WithLp.toLp 2 ∘ MeasurableEquiv.finTwoArrow.symm

lemma preserves : MeasurePreserving makePlane volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)

lemma planar_law (u : Motion.Time) :
    standard.map (evalAt u ∘ planar) =
      ((gaussianReal 0 u.val.toNNReal).prod (gaussianReal 0 u.val.toNNReal)).map makePlane := by
  haveI := standardReal_spec.gaussian
  let f := fun γ : RPath => γ u
  have hf : Measurable f := (show Continuous f by unfold f; fun_prop).measurable
  have he : evalAt u ∘ planar = makePlane ∘ Prod.map f f := by
    funext p
    ext i
    change xy (p.1 u) (p.2 u) i = makePlane (p.1 u, p.2 u) i
    fin_cases i
    · exact xy_zero _ _
    · exact xy_one _ _
  rw [← scalar_law, Measure.map_prod_map _ _ hf hf,
    Measure.map_map preserves.measurable (hf.prodMap hf), he]
  rfl

private lemma mid_ac : standard.map (evalAt middle ∘ planar) ≪ volume := by
  have hn : middle.val.toNNReal ≠ 0 := by norm_num [middle]
  have ha := gaussianReal_absolutelyContinuous 0 hn
  have hb := (ha.prod ha).map preserves.measurable
  rw [← Measure.volume_eq_prod, preserves.map_eq] at hb
  rw [planar_law]
  exact hb

private lemma start_zero : ∀ᵐ p ∂standard, planar p startTime = 0 := by
  have hm : Measurable (evalAt startTime ∘ planar) :=
    (evalAt _).measurable.comp planar.measurable
  apply ae_of_ae_map hm.aemeasurable (p := fun y => y = 0)
  rw [planar_law, show startTime.val = (0 : ℝ) from rfl, Real.toNNReal_zero,
    gaussianReal_zero_var, Measure.dirac_prod_dirac, Measure.map_dirac' preserves.measurable]
  simp only [ae_dirac_eq, Filter.eventually_pure]
  ext i
  fin_cases i <;> rfl

private def trajectory (x y : Plane) (t : ℝ) (w : BridgePath) (u : Motion.Time) : Plane :=
  x + u.val • (y - x) + √(2*t) • pin w u

private def follows (A : Set Plane) (x y : Plane) : Set (ℝ × BridgePath) :=
  {z | ∀ u, trajectory x y z.1 z.2 u ∈ A}

private lemma trajectory_continuous (x y : Plane) :
    Continuous (fun q : (ℝ × BridgePath) × Motion.Time =>
      trajectory x y q.1.1 q.1.2 q.2) := by
  have hp : Continuous (fun q : (ℝ × BridgePath) × Motion.Time => pin q.1.2) :=
    continuous_pin.comp (continuous_snd.comp continuous_fst)
  unfold trajectory
  fun_prop

private lemma open_follows (K : Body) (x y : Plane) :
    IsOpen (follows (interior K.pts) x y) := by
  let S := {q : (ℝ × BridgePath) × Motion.Time |
    trajectory x y q.1.1 q.1.2 q.2 ∉ interior K.pts}
  have hS : IsClosed S :=
    isOpen_interior.isClosed_compl.preimage (trajectory_continuous x y)
  have he : (follows (interior K.pts) x y)ᶜ = Prod.fst '' S := by
    ext z
    constructor
    · intro h
      simp only [mem_compl_iff, follows, mem_setOf_eq, not_forall] at h
      obtain ⟨u, hu⟩ := h
      exact ⟨(z, u), hu, rfl⟩
    rintro ⟨⟨z, u⟩, hu, rfl⟩ h
    exact hu (h u)
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_fst_of_compactSpace _ hS

private lemma closed_follows (K : Body) (x y : Plane) :
    IsClosed (follows K.pts x y) := by
  rw [follows, setOf_forall]
  apply isClosed_iInter
  intro u
  have hc : Continuous (fun z : ℝ × BridgePath => (z, u)) :=
    continuous_id.prodMk continuous_const
  exact K.compact.isClosed.preimage ((trajectory_continuous x y).comp hc)

private def tent (t : ℝ) (u : Motion.Time) := √(2*t) * (2 * (min u middle).val - u.val)

private lemma tent_pos {t : ℝ} (ht : 0 < t) {u : Motion.Time}
    (hu : 0 < u.val) (hu' : u.val < 1) : 0 < tent t u := by
  apply mul_pos (by positivity : 0 < √(2*t))
  rcases le_total u middle with h | h
  · rw [min_eq_left h]
    linarith
  rw [min_eq_right h, show middle.val = (1 : ℝ)/2 from rfl]
  linarith

private lemma trajectory_line (x y : Plane) (t : ℝ) (w : BridgePath) (v : Plane)
    (u : Motion.Time) :
    trajectory x y t (w + line v) u = trajectory x y t w u + tent t u • v := by
  have he : line v endpoint = v := by
    change (2 * (min endpoint middle).val) • v = v
    rw [min_eq_right (show middle ≤ endpoint from middle.property.2)]
    norm_num [middle]
  change x + u.val • (y - x) + √(2*t) •
    (w u + (2 * (min u middle).val) • v - u.val • (w endpoint + line v endpoint)) =
    x + u.val • (y - x) + √(2*t) • (w u - u.val • w endpoint) + tent t u • v
  rw [he]
  unfold tent
  module

private lemma interior_midpoint (K : Body) {x y : Plane}
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts)
    {t : ℝ} (ht : 0 < t) (w : BridgePath) :
    ∀ᵐ v ∂(volume : Measure Plane), (w + line v) startTime = 0 →
      (t, w + line v) ∈ follows K.pts x y →
      (t, w + line v) ∈ follows (interior K.pts) x y := by
  let S := {v : Plane | (t, w + line v) ∈ follows K.pts x y}
  have hs : Convex ℝ S := by
    intro v hv z hz a b ha hb hab u
    have h := K.convex (hv u) (hz u) ha hb hab
    change trajectory x y t (w + line (a • v + b • z)) u ∈ K.pts
    change a • trajectory x y t (w + line v) u + b • trajectory x y t (w + line z) u ∈
      K.pts at h
    rw [trajectory_line, trajectory_line] at h
    rw [trajectory_line]
    have eq := Convex.combo_self hab (trajectory x y t w u)
    convert h using 1
    linear_combination (norm := module) -eq
  have hf : ∀ᵐ v ∂(volume : Measure Plane), v ∉ frontier S := by
    rw [ae_iff]
    simpa using hs.addHaar_frontier volume
  filter_upwards [hf] with v hv hz h u
  have hi : v ∈ interior S := by
    by_contra hn
    exact hv ⟨subset_closure h, hn⟩
  change trajectory x y t (w + line v) u ∈ interior K.pts
  rcases u.property.1.eq_or_lt with hu | hu
  · have he : u = startTime := Subtype.ext hu.symm
    subst u
    change x + (0 : ℝ) • (y-x) + √(2*t) • ((w + line v) startTime -
      (0 : ℝ) • (w + line v) endpoint) ∈ interior K.pts
    simpa [hz] using hx
  rcases u.property.2.eq_or_lt with hu' | hu'
  · have he : u = endpoint := Subtype.ext hu'
    subst u
    change x + (1 : ℝ) • (y-x) + √(2*t) • ((w + line v) endpoint -
      (1 : ℝ) • (w + line v) endpoint) ∈ interior K.pts
    simpa [add_comm x, sub_add_cancel] using hy
  rw [trajectory_line]
  have ho := (isOpenMap_add_left (trajectory x y t w u)).comp
    (isOpenMap_smul₀ (α := Plane) (tent_pos ht hu hu').ne')
  apply ho.mapsTo_interior _ hi
  intro z hz
  simpa only [trajectory_line, Function.comp_apply] using
    (show trajectory x y t (w + line z) u ∈ K.pts from hz u)

/-- A bridge between interior points almost surely cannot touch the
boundary without crossing it. The conditioning variable is the midpoint
of the original Brownian motion, before pinning. -/
theorem no_touch (K : Body) {t : ℝ} (ht : 0 < t) {x y : Plane}
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) :
    ∀ᵐ p ∂standard, p ∈ closedSurvives K t x y → p ∈ survives K t x y := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let R := residual ∘ planar
  let M := evalAt middle ∘ planar
  have hr : Measurable R := residual.measurable.comp planar.measurable
  have hm : Measurable M := (evalAt _).measurable.comp planar.measurable
  let W := fun q : BridgePath × Plane => q.1 + line q.2
  let P := fun q : BridgePath × Plane =>
    W q startTime = 0 → (t, W q) ∈ follows K.pts x y →
      (t, W q) ∈ follows (interior K.pts) x y
  have hW : Continuous W := by unfold W; fun_prop
  have hP : MeasurableSet {q | P q} := by
    have ha : Continuous (fun q => (t, W q)) := continuous_const.prodMk hW
    have hb : IsClosed {q | W q startTime = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    simp only [P, imp_iff_not_or]
    exact hb.measurableSet.compl.union
      (((closed_follows K x y).preimage ha).measurableSet.compl.union
        ((open_follows K x y).preimage ha).measurableSet)
  have hj : ∀ᵐ q ∂standard.map (fun p => (R p, M p)), P q := by
    rw [independent.map_prod_eq_prod_map_map hr.aemeasurable hm.aemeasurable]
    refine (Measure.ae_prod_iff_ae_ae hP).mpr ?_
    filter_upwards with w
    exact (interior_midpoint K hx hy ht w).filter_mono mid_ac.ae_le
  filter_upwards [ae_of_ae_map (hr.prodMk hm).aemeasurable hj, start_zero] with p hp hz
  have he : W (R p, M p) = planar p := sub_add_cancel (planar p) _
  change W (R p, M p) startTime = 0 → (t, W (R p, M p)) ∈ follows K.pts x y →
    (t, W (R p, M p)) ∈ follows (interior K.pts) x y at hp
  rw [he] at hp
  exact hp hz

theorem spatial_continuous (K : Body) {t : ℝ} (ht : 0 < t) {x y : Plane}
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) :
    ContinuousAt (Function.uncurry (killed K t)) (x, y) :=
  regular K ht (no_touch K ht hx hy)

/-- A fixed endpoint outside the open domain forces zero kernel at every
time, including when the endpoint is on the boundary. -/
theorem zero_at_boundary (K : Body) (t : ℝ) (x y : Plane)
    (h : ¬ (x ∈ interior K.pts ∧ y ∈ interior K.pts)) : killed K t x y = 0 := by
  have he : ∀ᵐ p ∂standard, p ∉ survives K t x y := by
    filter_upwards [start_zero] with p hp hs
    apply h
    constructor
    · have hz := hs startTime
      change x + (0 : ℝ) • (y-x) + √(2*t) • (planar p startTime -
        (0 : ℝ) • planar p endpoint) ∈ interior K.pts at hz
      simpa [hp] using hz
    have hz := hs endpoint
    change x + (1 : ℝ) • (y-x) + √(2*t) • (planar p endpoint -
      (1 : ℝ) • planar p endpoint) ∈ interior K.pts at hz
    simpa [add_comm x, sub_add_cancel] using hz
  have hm : standard (survives K t x y) = 0 := by simpa using ae_iff.mp he
  simp [killed, Measure.real, hm]

private lemma survival_time (K : Body) {t : ℝ} (ht : 0 < t) {x y : Plane}
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts) :
    ContinuousAt (fun s => standard.real (survives K s x y)) t := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let E := fun s => survives K s x y
  let f := fun s => (E s).indicator (1 : Construction.Pair → ℝ)
  have hm (s : ℝ) : MeasurableSet (E s) :=
    ((open_survives K s).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((x,y),p))).measurableSet
  have hi : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) standard :=
    Eventually.of_forall fun s => aestronglyMeasurable_const.indicator (hm s)
  have hb : ∀ᶠ s in 𝓝 t, ∀ᵐ p ∂standard, ‖f s p‖ ≤ (1 : ℝ) := by
    filter_upwards with s
    filter_upwards with p
    by_cases hp : p ∈ E s <;> simp [f, hp]
  have hl : ∀ᵐ p ∂standard, Tendsto (fun s => f s p) (𝓝 t) (𝓝 (f t p)) := by
    filter_upwards [no_touch K ht hx hy] with p hp
    have hc : Continuous (fun s : ℝ => (s, planar p)) := continuous_id.prodMk continuous_const
    apply tendsto_const_nhds.congr'
    by_cases hs : p ∈ E t
    · have he : ∀ᶠ s in 𝓝 t, p ∈ E s :=
        ((open_follows K x y).preimage hc).mem_nhds hs
      filter_upwards [he] with s hz
      exact (indicator_of_mem hs _).trans (indicator_of_mem hz _).symm
    have he : ∀ᶠ s in 𝓝 t, p ∉ closedSurvives K s x y :=
      ((closed_follows K x y).isOpen_compl.preimage hc).mem_nhds (fun h' => hs (hp h'))
    filter_upwards [he] with s hz
    have hn : p ∉ E s := fun h' => hz fun u => interior_subset (h' u)
    exact (indicator_of_notMem hs _).trans (indicator_of_notMem hn _).symm
  have hc := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    hi hb (integrable_const _) hl
  have he (s : ℝ) : (∫ p, f s p ∂standard) = standard.real (E s) :=
    integral_indicator_one (hm s)
  simp_rw [he] at hc
  exact hc

theorem time_continuous (K : Body) {t : ℝ} (ht : 0 < t) (x y : Plane) :
    ContinuousAt (fun s => killed K s x y) t := by
  by_cases h : x ∈ interior K.pts ∧ y ∈ interior K.pts
  · have hd : ContinuousAt (fun s => exp (-(dist x y)^2 / (4*s)) / (4*π*s)) t := by
      fun_prop (disch := positivity)
    exact hd.mul (survival_time K ht h.1 h.2)
  simp_rw [fun s => zero_at_boundary K s x y h]
  exact continuousAt_const

end Polygon.CornerRate.Kernel

