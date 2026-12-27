import Polygon.CornerRateAreaLaw
import Polygon.CornerRateAddNormals

/-! The area measure without a mixed-area inequality or equality case.
The only geometric input is the usual support integral formula,
total mass, and concentration on regular normals. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

structure MeasureLaw where
  measure : ∀ X, Figure X → AreaMeasure X
  total : ∀ K : Body, (measure K.pts (figure_body K)).ν.real univ = perimeter K

namespace MeasureLaw
variable {E W H : Set Plane} {T : Set ℝ} {s : ℝ} (P : MeasureLaw)

include P in
theorem polynomial : AreaPolynomial := by
  intro X Y hx hy s hs
  have he := (P.measure _ hx).scale hy hs
  rw [crossArea,scale_area hs] at he
  linarith only [he]

include P in
lemma cross_outer (he : Figure E) (hh : Figure H) (hw : Figure (normalOuter T H))
    (ht : normalOuter T E = E) :
    crossArea E (normalOuter T H) = crossArea E H := by
  refine le_antisymm ((P.measure E he).by_support he hw hh ht ?_)
    ((P.measure E he).by_support he hh hw ht ?_)
  · exact fun _ ht' => (hh.support_outer ht').le
  · exact fun _ ht' => (hh.support_outer ht').ge

lemma scaled_normals (hw : Figure W) (ht : normalOuter T W = W) (hs : 0 < s) :
    normalOuter T (s • W) = s • W := by
  apply Set.Subset.antisymm _ ((hw.smul _).inside_outer _)
  intro x hx
  refine Set.mem_smul_set.mpr ⟨s⁻¹ • x,?_,smul_inv_smul₀ hs.ne' x⟩
  rw [← ht]
  intro θ hθ
  have h := hx θ hθ
  rw [hw.support_scaled hs.le] at h
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hs]
  exact h

end MeasureLaw
end Polygon.CornerRate
