import Polygon.CapacityMoving
import Polygon.CapacityDensity
import Polygon.CapacityLocalization

/-! From the ordinary product and integration by parts identities to
localization of relative spectral energy along a weakly convergent subsequence. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {g : ℕ → C(Ω,ℝ)}

def LawsConverge (D : Calculus C.inclusion Ω W) (hE : ∀ i, 0 < (P i).energy 0)
    (φ : ℕ → ℕ) (μ : ProbabilityMeasure Ω) : Prop :=
  ∀ f : C(Ω,ℝ), Tendsto (fun i => ∫ z, (f z)^2
    ∂(D.law ((P (φ i)).missing 0) (hE (φ i)) : Measure Ω)) atTop
      (𝓝 (∫ z, (f z)^2 ∂(μ : Measure Ω)))

theorem extract_law (D : Calculus C.inclusion Ω W) (hE : ∀ i, 0 < (P i).energy 0) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure Ω), StrictMono φ ∧ LawsConverge D hE φ μ :=
  weak_compactness (fun i => D.law ((P i).missing 0) (hE i))

def Moving.localization (M : Moving D g) (hE : ∀ i, 0 < (P i).energy 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : ProbabilityMeasure Ω} (hw : LawsConverge D hE φ μ) :
    Localization (C.subseq hφ) (fun j a => g j a) (μ : Measure Ω) Ω D.smooth where
  measures := fun i => D.law ((P (φ i)).missing 0) (hE (φ i))
  probability := fun i => (D.law _ (hE (φ i))).property
  test := fun t a => t.val a
  restrict := fun t a => t.val a
  integrable := fun t =>
    (t.val.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  weak := fun t => hw t.val
  mult := D.mult
  product_rule := fun t => ⟨‖D.deriv t‖,Eventually.of_forall fun i =>
    D.product _ (hE (φ i)) t⟩
  parts := by
    intro t
    refine ⟨2*‖D.deriv t‖ + ‖D.lap t‖*‖C.inclusion‖,by positivity,?_⟩
    filter_upwards with i v hv
    exact D.by_parts_bound t _ v
      ((P (φ i)).missing_orthogonal 0 (M.stable t (φ i) v hv))
  quotient := fun i => M.quotient (φ i)
  preserves := fun i => M.preserves (φ i)
  identifies := fun i => M.identifies (φ i)
  approximation := by
    intro j ε he
    obtain ⟨t,ht,hlim⟩ := uniform_tests _ D.separates (M.converges j) he
    obtain ⟨A,hA⟩ := M.bounded j
    refine ⟨t,A+‖D.deriv t‖,ht,?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually hlim,hφ.tendsto_atTop.eventually hA]
      with i hi hj v _
    exact M.estimate t _ j v hi hj

end Polygon.Capacity
