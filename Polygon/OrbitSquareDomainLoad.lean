import Polygon.OrbitSquareDomainMode

/-! Continuous volume loads in the physical Dirichlet space. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Tail.Physical
open scoped RealInnerProductSpace

variable {R : Body}

lemma load_memLp (R : Body) (f : Plane → ℝ) (hf : Continuous f) :
    MemLp (R.pts.indicator f) 2 volume := by
  apply (memLp_indicator_iff_restrict R.compact.measurableSet).mpr
  haveI : IsFiniteMeasure (volume.restrict R.pts) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact R.compact.measure_lt_top⟩
  obtain ⟨C,hC⟩ := R.compact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem R.compact.measurableSet).mono hC)

def load (R : Body) (f : Plane → ℝ) (hf : Continuous f) : H R →L[ℝ] ℝ :=
  (innerSL ℝ ((load_memLp R f hf).toLp _)).comp (embed R)

lemma load_apply (R : Body) (f : Plane → ℝ) (hf : Continuous f) (v : H R) :
    load R f hf v = ∫ p in R.pts, f p * embed R v p := by
  change ⟪(load_memLp R f hf).toLp _,embed R v⟫ = _
  rw [L2.inner_def,← integral_indicator R.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards [(load_memLp R f hf).coeFn_toLp] with p hp
  rw [Real.inner_apply,hp,indicator_mul_left]

theorem load_mode (hR : Regular 4 R) (f : Plane → ℝ) (hf : Continuous f) (m n : ℕ) :
    load R f hf (mode hR m n) = ∫ p in R.pts, f p * wave m n p := by
  rw [load_apply]
  apply integral_congr_ae
  filter_upwards [(mode_embed hR m n).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem R.compact.measurableSet] with p hp hp'
  rw [hp, indicator_of_mem hp']

end Polygon.Square.Domain
