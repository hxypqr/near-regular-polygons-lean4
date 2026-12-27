import Polygon.BridgeSphere

/-! # Total area and symmetry of latitude -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

lemma area : surface.real univ = 4*π := by
  let L : Space ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((stdOrthonormalBasis ℝ Space).reindex (finCongr dim)).repr
  have he : ball (0 : Space) 1 = L ⁻¹' ball 0 1 := by
    ext z
    simp
  rw [surface,Measure.toSphere_real_apply_univ,dim,he,
    L.measurePreserving.measureReal_preimage measurableSet_ball.nullMeasurableSet,
    Measure.real_def,EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

lemma reflect_latitude (t : ℝ) :
    surface.real {u : Unit | latitude u ≤ -t} = surface.real {u : Unit | t ≤ latitude u} := by
  have h := act_preserving (LinearIsometryEquiv.neg ℝ (E := Space))
  rw [← h.measureReal_preimage (measurableSet_le measurable_const
    latitude_cont.measurable).nullMeasurableSet]
  congr 1
  ext u
  change latitude u ≤ -t ↔ t ≤ axial (-u.val)
  rw [map_neg,le_neg,latitude]

lemma complements (t : ℝ) :
    surface.real {u : Unit | latitude u ≤ t} = 4*π - surface.real {u : Unit | t < latitude u} := by
  have h : {u : Unit | latitude u ≤ t} = {u : Unit | t < latitude u}ᶜ := by
    ext u
    simp
  rw [h,measureReal_compl (measurableSet_lt measurable_const latitude_cont.measurable),area]

end Polygon.Hinge.Tent.FourBridge.Spherical
