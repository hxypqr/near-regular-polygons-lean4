import Polygon.OrbitSquareDomainBase

/-! Area calibration of the regular square. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set

variable {R : Body}

lemma area_eq_one (hR : Regular 4 R) : area R = 1 := by
  rw [area, Measure.real, ← coords_preimage hR, coords_volume.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change ((volume.prod volume) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).toReal = 1
  rw [Measure.prod_prod]
  norm_num [Real.volume_Icc]

end Polygon.Square.Domain
