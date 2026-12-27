import Polygon.ClusterChart
import Polygon.Hinge

/-! # Boundary responses and the spectral shifts of convex cuts

The cluster coefficients are integrals of squares of boundary quotients.
A polynomial bound and summability of the reference heat trace allow
integration before grouping the individual terms into eigenspaces.
This supplies both the summability and the four-time sign required in
`ShiftData`, using a common bridge comparison for all cut measures.
-/

noncomputable section
namespace Polygon
namespace Clusters

open MeasureTheory Filter Real
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {z : ℕ → ℝ}
    {g : ℕ → Y → ℝ} {μ : Measure Y} [IsProbabilityMeasure μ]

/-- Polynomial growth of squared normal derivative quotients up to the
vertices. The use of 1+λ also accommodates small eigenvalues. -/
def Growth (z : ℕ → ℝ) (g : ℕ → Y → ℝ) : Prop :=
  (∀ j, Measurable (g j)) ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ j x, (g j x)^2 ≤ C*(1+z j)^m

def boundaryTerm (z : ℕ → ℝ) (g : ℕ → Y → ℝ) (t : ℝ) (j : ℕ) (x : Y) :=
  4*π*t^2*exp (-t*z j)*(g j x)^2

def boundaryProfile (z : ℕ → ℝ) (g : ℕ → Y → ℝ) (t : ℝ) (x : Y) :=
  ∑' j, boundaryTerm z g t j x

def levelWeight (z : ℕ → ℝ) (g : ℕ → Y → ℝ) (μ : Measure Y) (Λ : Set.range z) :=
  ∑' j : ↥(level z ⁻¹' {Λ}), ∫ x, (g j.val x)^2 ∂μ

theorem Growth.integrable (hg : Growth z g) (j : ℕ) :
    Integrable (fun x => (g j x)^2) μ := by
  obtain ⟨hm,m,C,_,h⟩ := hg
  refine Integrable.of_bound ((hm j).pow_const 2).aestronglyMeasurable
    (C*(1+z j)^m) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h _ _

theorem Growth.levelWeight_eq (hg : Growth z g) (μ : Measure Y) [IsProbabilityMeasure μ]
    (Λ : Set.range z) (J : Finset ℕ) (hJ : ∀ j, j ∈ J ↔ z j = Λ.val) :
    levelWeight z g μ Λ = ∫ x, ∑ j ∈ J, (g j x)^2 ∂μ := by
  have he : level z ⁻¹' {Λ} = (J : Set ℕ) := by
    ext j
    rw [Set.mem_preimage,Set.mem_singleton_iff,Finset.mem_coe,hJ]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [integral_finsetSum J (fun j _ => hg.integrable j),levelWeight,he]
  exact J.tsum_subtype' (fun j => ∫ x, (g j x)^2 ∂μ)

/-- Absorb polynomial growth in half of the heat weight. -/
theorem heat_poly {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (m : ℕ) :
    exp (-t*r)*(1+r)^m ≤ (m.factorial:ℝ)/(t/2)^m * exp (t/2) * exp (-(t/2)*r) := by
  have h := pow_div_factorial_le_exp (t/2*(1+r)) (by positivity) m
  rw [mul_pow,div_le_iff₀ (by positivity),mul_comm ((t/2)^m)] at h
  have h' := (le_div_iff₀ (by positivity : 0 < (t/2)^m)).mpr h
  refine (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans_eq ?_
  rw [show t/2*(1+r) = t/2 + t/2*r by ring,exp_add,
    show -(t/2)*r = -t*r + t/2*r by ring,exp_add]
  ring

theorem Growth.dominator (hg : Growth z g) (hz : ∀ j, 0 ≤ z j)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => exp (-(t/2)*z j))) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j x, ‖boundaryTerm z g t j x‖ ≤ u j := by
  obtain ⟨_,m,C,hC,h⟩ := hg
  refine ⟨_,hs.mul_left (4*π*t^2*C*((m.factorial:ℝ)/(t/2)^m*exp (t/2))),?_⟩
  intro j x
  unfold boundaryTerm
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (h j x) (by positivity)) ?_
  have he := mul_le_mul_of_nonneg_left (heat_poly ht (hz j) m)
    (by positivity : 0 ≤ 4*π*t^2*C)
  convert he using 1 <;> ring

theorem Growth.response_hasSum (hg : Growth z g) (hz : ∀ j, 0 ≤ z j)
    (μ : Measure Y) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j => exp (-(t/2)*z j))) :
    HasSum (response (levelWeight z g μ) t) (∫ x, boundaryProfile z g t x ∂μ) := by
  obtain ⟨u,hu,h⟩ := hg.dominator hz ht hs
  have hn (j : ℕ) : AEStronglyMeasurable (boundaryTerm z g t j) μ :=
    ((hg.integrable (μ := μ) j).const_mul _).aestronglyMeasurable
  have hsum : HasSum (fun j => ∫ x, boundaryTerm z g t j x ∂μ)
      (∫ x, boundaryProfile z g t x ∂μ) :=
    hasSum_integral_of_dominated_convergence (F := boundaryTerm z g t) (fun j _ => u j)
      hn (fun j => Eventually.of_forall (h j)) (Eventually.of_forall fun _ => hu)
      (integrable_const _) (Eventually.of_forall fun x =>
        (Summable.of_norm_bounded hu (fun j => h j x)).hasSum)
  convert hsum.tsum_fiberwise (level z) using 1 <;> try rfl
  funext Λ
  unfold response levelWeight
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have he : z j.val = Λ.val := congrArg Subtype.val (show level z j.val = Λ from j.property)
  simp only [boundaryTerm,he,integral_const_mul]

/-- The test functions are the limiting reference profile. A separate
mixing measure is allowed for each cut. -/
def AsMixture (Θ : Type*) [MeasurableSpace Θ] (q : ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (z : ℕ → ℝ) (g : ℕ → Y → ℝ) (μ : Measure Y) : Prop :=
  ∃ (ν : Measure Θ) (F : Θ → ℝ → ℝ), IsProbabilityMeasure ν ∧
    (∀ᵐ a ∂ν, Hinge.Extreme q J (F a)) ∧
    (∀ t : ℝ, 0 < t → Integrable (fun a => F a t) ν) ∧
    ∀ t : ℝ, 0 < t → (∫ x, boundaryProfile z g t x ∂μ) = ∫ a, F a t ∂ν

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {X : Ω → ℝ}
    {q : ℝ → ℝ} {J : ℝ → ℝ → ℝ}

theorem Growth.response_detection (hg : Growth z g) (hz : ∀ j, 0 ≤ z j)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*z j)))
    (hb : Hinge.Bridge ρ X q J) (hm : AsMixture Θ q J z g μ) :
    (∀ t > 0, Summable (response (levelWeight z g μ) t)) ∧
    Four.Detection (fun t => ∑' Λ, response (levelWeight z g μ) t Λ) := by
  obtain ⟨ν,F,hν,hF,hi,he⟩ := hm
  have hu (t : ℝ) (ht : 0 < t) := hg.response_hasSum hz μ ht (hs _ (by positivity))
  exact ⟨fun t ht => (hu t ht).summable,Hinge.detection hb F hF hi
    (fun t ht => (hu t ht).tsum_eq.trans (he t ht))⟩

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Boundary (R : Body) := ↥(frontier R.pts)

/-- The subsequence and formula of the convex cut lemma, expressed
directly by finite sums over each eigenspace. A is the permitted class
of boundary measures, without any heat observations in its definition. -/
def BoundaryLimits (D : Atlas n R E) (g : ℕ → Boundary R → ℝ)
    (A : Measure (Boundary R) → Prop) : Prop :=
  ∀ K : ℕ → Body, Approaches K R → (∀ i, 0 < loss D.Q (K i)) →
    ∃ (φ : ℕ → ℕ) (μ : Measure (Boundary R)), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      A μ ∧ ∀ (Λ : Set.range (eigen R)) (I : Finset ℕ),
        (∀ j, j ∈ I ↔ eigen R j = Λ.val) →
        Tendsto (fun i => (∑ j ∈ I, (eigen (K (φ i)) j - eigen (D.Q (K (φ i))) j)) /
          loss D.Q (K (φ i))) atTop (𝓝 (∫ x, ∑ j ∈ I, (g j x)^2 ∂μ))

theorem shift_data_of_boundary (D : Chart n R E) {g : ℕ → Boundary R → ℝ}
    {A : Measure (Boundary R) → Prop} (h : BoundaryLimits D.toAtlas g A)
    (hg : Growth (eigen R) g) (hz : ∀ j, 0 ≤ eigen R j)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*eigen R j)))
    (hb : Hinge.Bridge ρ X q J)
    (hm : ∀ μ : Measure (Boundary R), IsProbabilityMeasure μ → A μ →
      AsMixture Θ q J (eigen R) g μ) : ShiftData D := by
  intro K hK hp
  obtain ⟨φ,μ,hφ,hμ,ha,hg'⟩ := h K hK hp
  refine ⟨φ,levelWeight (eigen R) g μ,hφ,?_,hg.response_detection hz hs hb (hm μ hμ ha)⟩
  intro Λ I hI
  rw [hg.levelWeight_eq μ Λ I hI]
  exact hg' Λ I hI

/-! A geometric mixing condition on the folded half-side. -/

/-- Evaluate a continuous test function against one normalized hinge.
A zero knot denotes a vertex, as do parameters outside the half-side. -/
def knot (q f : ℝ → ℝ) (a : ℝ) :=
  if a ∈ Set.Ioc (0:ℝ) (1/2) then
    Hinge.normFactor (fun s => q s * f s) a / Hinge.normFactor q a
  else f 0

private theorem primitive_continuous {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (1/2))) :
    ContinuousOn (fun a => ∫ s in (0:ℝ)..a, f s) (Set.Icc 0 (1/2)) := by
  have h : IntegrableOn f (Set.uIcc 0 (1/2)) volume := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact hf.integrableOn_compact isCompact_Icc
  simpa only [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] using
    intervalIntegral.continuousOn_primitive_interval h

private theorem factor_continuous {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (1/2))) :
    ContinuousOn (Hinge.normFactor f) (Set.Icc 0 (1/2)) := by
  have hsf : ContinuousOn (fun s => s*f s) (Set.Icc 0 (1/2)) := continuousOn_id.mul hf
  refine ((continuousOn_id.mul (primitive_continuous hf)).sub
    (primitive_continuous hsf)).congr ?_
  intro a ha
  have hi : IntervalIntegrable f volume 0 a :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le ha.1]
      exact hf.mono (Set.Icc_subset_Icc le_rfl ha.2))
  have hi' : IntervalIntegrable (fun s => s*f s) volume 0 a :=
    hi.continuousOn_mul continuousOn_id
  change (∫ s in (0:ℝ)..a, (a-s)*f s) =
    a*(∫ s in (0:ℝ)..a, f s) - ∫ s in (0:ℝ)..a, s*f s
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (hi.const_mul _) hi']
  simp_rw [sub_mul]

theorem knot_integrable (hq : Hinge.Weight q) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (1/2))) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (knot q f) ν := by
  have hm : Measurable (knot q f) :=
    ContinuousOn.measurable_piecewise
      (((factor_continuous (hq.cont.mul hf)).mono Set.Ioc_subset_Icc_self).div
        ((factor_continuous hq.cont).mono Set.Ioc_subset_Icc_self)
        (fun _ h => (hq.bounds h.1 h.2).1.ne')) continuousOn_const measurableSet_Ioc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun a => ?_)
  unfold knot
  split
  · rename_i ha
    have hn := (hq.bounds ha.1 ha.2).1
    rw [norm_div,Real.norm_of_nonneg hn.le,div_le_iff₀ hn]
    unfold Hinge.normFactor
    refine (intervalIntegral.norm_integral_le_integral_norm ha.1.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have hu : ContinuousOn (fun s => (a-s)*(q s*f s)) (Set.uIcc 0 a) := by
      rw [Set.uIcc_of_le ha.1.le]
      exact (continuousOn_const.sub continuousOn_id).mul
        ((hq.cont.mul hf).mono (Set.Icc_subset_Icc le_rfl ha.2))
    refine intervalIntegral.integral_mono_on_of_le_Ioo ha.1.le
      (hu.norm.intervalIntegrable) ((hq.integrable ha.1 ha.2).const_mul C) ?_
    intro s hs
    have hp := mul_nonneg (sub_nonneg.mpr hs.2.le) (hq.pos s hs.1 (hs.2.le.trans ha.2)).le
    rw [← mul_assoc,norm_mul,Real.norm_of_nonneg hp,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC s ⟨hs.1.le,hs.2.le.trans ha.2⟩) hp
  · exact hC 0 ⟨le_rfl,by norm_num⟩

/-- Fold the right half of each side onto the left half, sending both
vertices to zero. The condition involves continuous tests and q only. -/
def FoldedCut (s : Y → ℝ) (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 (1/2)) →
      (∫ x, f (s x) ∂μ) = ∫ a, knot q f a ∂ν

/-- Spectral symmetry of the reference polygon and continuity up to
the vertices. -/
def SideProfile (z : ℕ → ℝ) (g : ℕ → Y → ℝ) (s : Y → ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, s x ∈ Set.Icc (0:ℝ) (1/2)) ∧
    ∀ t : ℝ, 0 < t → ContinuousOn (J t) (Set.Icc 0 (1/2)) ∧
      ∀ x, boundaryProfile z g t x = J t (s x)

omit [IsProbabilityMeasure μ] in
theorem FoldedCut.asMixture {s : Y → ℝ} (hc : FoldedCut s q μ)
    (hq : Hinge.Weight q) (hp : SideProfile z g s J) : AsMixture ℝ q J z g μ := by
  obtain ⟨ν,hν,hm⟩ := hc
  refine ⟨ν,fun a t => knot q (J t) a,hν,Eventually.of_forall ?_,
    fun t ht => knot_integrable hq (hp.2 t ht).1 ν,?_⟩
  · intro a
    by_cases ha : a ∈ Set.Ioc (0:ℝ) (1/2)
    · refine Or.inr ⟨a,ha.1,ha.2,?_⟩
      funext t
      simp only [knot,if_pos ha]
      rfl
    · exact Or.inl (funext fun t => by simp only [knot,if_neg ha])
  · intro t ht
    obtain ⟨hj,h⟩ := hp.2 t ht
    simp_rw [h]
    exact hm _ hj

theorem shift_data_of_folded_cuts (D : Chart n R E) {g : ℕ → Boundary R → ℝ}
    {s : Boundary R → ℝ} (h : BoundaryLimits D.toAtlas g (FoldedCut s q))
    (hg : Growth (eigen R) g) (hz : ∀ j, 0 ≤ eigen R j)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*eigen R j)))
    (hb : Hinge.Bridge ρ X q J) (hp : SideProfile (eigen R) g s J) :
    ShiftData D :=
  shift_data_of_boundary D h hg hz hs hb fun _ _ hc => hc.asMixture hb.1 hp

theorem cut_limits_of_folded_cuts (D : Chart n R E) (S : SpectrumFacts)
    (hcomplete : ∀ H, ∃ r : ℝ, ∀ j, j < D.m H ↔ eigen R j ≤ r)
    (hcont : ∀ K : ℕ → Body, Approaches K R → ∀ j,
      Tendsto (fun i => eigen (K i) j) atTop (𝓝 (eigen R j)))
    {g : ℕ → Boundary R → ℝ} {s : Boundary R → ℝ}
    (h : BoundaryLimits D.toAtlas g (FoldedCut s q)) (hg : Growth (eigen R) g)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*eigen R j)))
    (hb : Hinge.Bridge ρ X q J) (hp : SideProfile (eigen R) g s J) : D.CutLimits :=
  cut_limits_of_shifts D S hcomplete hcont
    (shift_data_of_folded_cuts D h hg (S.nonneg R) hs hb hp)

/-- The real power in the corner estimate can be rounded up, independently
of its being an integer. In the bridge application the exponent is 1+ν. -/
theorem growth_of_power [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (hc : ∀ j, Continuous (g j)) (hz : ∀ j, 0 ≤ z j)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (h : ∀ j x, (g j x)^2 ≤ C*(z j)^p) :
    Growth z g := by
  refine ⟨fun j => (hc j).measurable,⌈p⌉₊,C,hC,?_⟩
  intro j x
  refine (h j x).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (hz j) (by linarith : z j ≤ 1+z j) hp).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hz j]) (Nat.le_ceil p))

theorem Growth.continuous [TopologicalSpace Y] (hg : Growth z g)
    (hc : ∀ j, Continuous (g j)) (hz : ∀ j, 0 ≤ z j) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j => exp (-(t/2)*z j))) : Continuous (boundaryProfile z g t) := by
  obtain ⟨u,hu,h⟩ := hg.dominator hz ht hs
  exact continuous_tsum (f := boundaryTerm z g t)
    (fun j => continuous_const.mul ((hc j).pow 2)) hu h

/-- For one continuous parametrization γ of a half-side it suffices to
identify the profile via symmetry. The continuity conclusion is supplied
by the heat trace and the polynomial growth estimate. -/
theorem Growth.sideProfile [TopologicalSpace Y] (hg : Growth z g)
    (hc : ∀ j, Continuous (g j)) (hz : ∀ j, 0 ≤ z j)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*z j)))
    {s : Y → ℝ} (hs' : ∀ x, s x ∈ Set.Icc (0:ℝ) (1/2)) (γ : ℝ → Y)
    (hγ : ContinuousOn γ (Set.Icc 0 (1/2))) (hγ' : ∀ a ∈ Set.Icc (0:ℝ) (1/2), s (γ a) = a)
    (he : ∀ t : ℝ, 0 < t → ∀ x, boundaryProfile z g t x = J t (s x)) :
    SideProfile z g s J := by
  refine ⟨hs',fun t ht => ⟨?_,he t ht⟩⟩
  refine ((hg.continuous hc hz ht (hs _ (by positivity))).comp_continuousOn hγ).congr ?_
  intro a ha
  rw [Function.comp_apply,he t ht,hγ' a ha]

/-- A positive superposition before normalization. On the folded side
the test at a positive knot is the integral against q(s)(a-s) on [0,a].
The atom at zero records vertex mass. -/
def HingeCut (s : Y → ℝ) (q : ℝ → ℝ) (μ : Measure Y) : Prop :=
  ∃ ν : Measure ℝ, ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 (1/2)) →
    (∫ x, f (s x) ∂μ) = ∫ a, if a ∈ Set.Ioc (0:ℝ) (1/2) then
      Hinge.normFactor (fun r => q r*f r) a else f 0 ∂ν

/-- Absorb the hinge normalization into the outer measure. Its original
mass need not be finite. The constant test proves the resulting law is
a probability measure. -/
theorem HingeCut.normalize {s : Y → ℝ} (h : HingeCut s q μ) (hq : Hinge.Weight q) :
    FoldedCut s q μ := by
  obtain ⟨ν,he⟩ := h
  let w := fun a => if a ∈ Set.Ioc (0:ℝ) (1/2) then Hinge.normFactor q a else 1
  let ν' := ν.withDensity (fun a => ENNReal.ofReal (w a))
  have hw : Measurable w := ContinuousOn.measurable_piecewise
    ((factor_continuous hq.cont).mono Set.Ioc_subset_Icc_self)
    continuousOn_const measurableSet_Ioc
  have hw' (a) : 0 < w a := by
    unfold w
    split
    · rename_i ha
      exact (hq.bounds ha.1 ha.2).1
    · norm_num
  have htest (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 (1/2))) :
      (∫ x, f (s x) ∂μ) = ∫ a, knot q f a ∂ν' := by
    unfold ν'
    rw [he f hf,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun a => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (hw' a).le]
    unfold w knot
    split
    · rename_i ha
      rw [mul_div_cancel₀ _ (hq.bounds ha.1 ha.2).1.ne']
    · rw [one_mul]
  refine ⟨ν',?_,htest⟩
  have hone : knot q (fun _ => 1) = fun _ => 1 := by
    funext a
    unfold knot
    simp only [mul_one]
    split
    · rename_i ha
      exact div_self (hq.bounds ha.1 ha.2).1.ne'
    · rfl
  have hmass := htest (fun _ => 1) continuousOn_const
  rw [hone,integral_const,integral_const,probReal_univ,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,measureReal_def] at hmass
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hmass.symm⟩

theorem shift_data_of_hinge_cuts (D : Chart n R E) {g : ℕ → Boundary R → ℝ}
    {s : Boundary R → ℝ} (h : BoundaryLimits D.toAtlas g (HingeCut s q))
    (hg : Growth (eigen R) g) (hz : ∀ j, 0 ≤ eigen R j)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*eigen R j)))
    (hb : Hinge.Bridge ρ X q J) (hp : SideProfile (eigen R) g s J) :
    ShiftData D :=
  shift_data_of_boundary D h hg hz hs hb
    fun _ _ hc => (hc.normalize hb.1).asMixture hb.1 hp

end Clusters
end Polygon
