import Polygon.OrbitSeamParts

/-! # A uniform gain of one power of h on a noncritical disk -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FastPatch
open Filter Topology Real Set MeasureTheory Hexagon.Packet
open scoped ContDiff
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} {U P : Set W} {φ : W → E → ℝ} {a : W → E → ℂ}
    {d : E}

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {w : W} {h : ℝ}

def osc (F : E → ℝ) (h : ℝ) (x : E) := phase (F x / h)

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma regular.diff (hp : regular U K φ d) (hw : w ∈ U) {y : E} (hy : y ∈ K) (h : ℝ) :
    DifferentiableAt ℝ (osc (φ w) h) y ∧
    fderiv ℝ (osc (φ w) h) y d = (Complex.I / h) * osc (φ w) h y *
      (fderiv ℝ (φ w) y d : ℂ) := by
  have hb := (slice (hp.1 _ hw _ hy)).differentiableAt (by simp)
  have ht : HasDerivAt phase (Complex.I * phase (φ w y / h)) (φ w y / h) := by
    convert! ((hasDerivAt_id' (φ w y / h)).ofReal_comp.mul_const Complex.I).cexp using 1
    simp [phase,mul_comm]
  have hh : HasFDerivAt (fun x => φ w x / h) (h⁻¹ • fderiv ℝ (φ w) y) y := by
    rw [show (fun x => φ w x / h) = h⁻¹ • φ w by ext; simp [div_eq_inv_mul]]
    exact hb.hasFDerivAt.const_smul h⁻¹
  have hg := ht.hasFDerivAt.comp y hh
  refine ⟨hg.differentiableAt,?_⟩
  unfold osc
  rw [show fderiv ℝ (fun x => phase (φ w x / h)) y = _ from hg.fderiv]
  simp [Complex.real_smul,div_eq_mul_inv]
  ring

omit [FiniteDimensional ℝ E] in
lemma symbol.int (ha : symbol U K a) (hk : IsCompact K) (hp : regular U K φ d)
    (hw : w ∈ U) (h : ℝ) :
    Integrable (fun x => osc (φ w) h x * a w x) := by
  let g := fun x => osc (φ w) h x * a w x
  have he : K.indicator g = g := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    have hn : a w x = 0 := by_contra fun hh => hx (ha.2 w hw (subset_tsupport _ hh))
    simp [g,hx,hn]
  have hc : ContinuousOn g K := fun x hx =>
    ((hp.diff hw hx h).1.continuousAt.mul
      (slice (ha.1 w hw x trivial)).continuousAt).continuousWithinAt
  change Integrable g
  rw [← he]
  exact (hc.integrableOn_compact hk).integrable_indicator hk.measurableSet

lemma one_power (ha : symbol U K a) (ho : IsOpen U) (hk : IsCompact K)
    (hp : regular U K φ d) (hw : w ∈ U) (hh : 0 < h) :
    ‖∫ x, osc (φ w) h x * a w x‖ =
      h * ‖∫ x, osc (φ w) h x * step d (divide φ d a) w x‖ := by
  let g := divide φ d a
  have hg : symbol U K g := ha.quotient ho hk.isClosed hp
  have he : (fun x => fderiv ℝ (osc (φ w) h) x d * g w x) =
      (fun x => (Complex.I / h) * (osc (φ w) h x * a w x)) := by
    funext x
    by_cases hx : x ∈ K
    · have hn : (fderiv ℝ (φ w) x d : ℂ) ≠ 0 := by exact_mod_cast hp.2 w hw x hx
      rw [(hp.diff hw hx h).2]
      unfold g divide
      field_simp
    have hz : a w x = 0 := by_contra fun h' => hx (ha.2 w hw (subset_tsupport _ h'))
    simp [g,divide,hz]
  have hi : Integrable (fun x => fderiv ℝ (osc (φ w) h) x d * g w x) := by
    rw [he]
    exact (ha.int hk hp hw h).const_mul _
  have hu := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi
    ((hg.deriv d).int hk hp hw h) (hg.int hk hp hw h)
    (fun x hx => (hp.diff hw (hg.2 _ hw hx) h).1)
    (fun x _ => (slice (hg.1 _ hw x trivial)).differentiableAt (by simp))
  rw [he,integral_const_mul] at hu
  change _ = h * ‖∫ x, osc (φ w) h x * fderiv ℝ (g w) x d‖
  rw [hu,norm_neg,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  field_simp

end Polygon.Transfer.NormalForm.Sectors.FastPatch
