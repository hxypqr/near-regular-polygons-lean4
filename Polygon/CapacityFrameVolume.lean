import Polygon.CapacityArea
import Polygon.CapacityFrames

/-! Contact coordinates preserve the standard area measure of the plane.
The resulting formula is expressed on the actual aligned bodies. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Filter Set OrbitMark
open scoped ENNReal RealInnerProductSpace

variable {c v : Plane}

private def axes (v : Plane) (hv : ‖v‖ = 1) : Plane →ₗᵢ[ℝ] Plane where
  toFun x := x 0 • turn v - x 1 • v
  map_add' x y := by
    dsimp only [PiLp.add_apply]
    module
  map_smul' r x := by
    change (r * x 0) • turn v - (r * x 1) • v = r • (x 0 • turn v - x 1 • v)
    module
  norm_map' x := by
    have ht : ‖turn v‖^2 = ‖v‖^2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,turn, add_comm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖x 0 • turn v - x 1 • v‖^2 = _
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm,turn_orthogonal,mul_pow,mul_pow,ht,hv,EuclideanSpace.real_norm_sq_eq x,
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs]

theorem frame_volume (c : Plane) (hv : ‖v‖ = 1) :
    MeasurePreserving (frame c v) (volume.prod volume) volume ∧ MeasurableEmbedding (frame c v) := by
  let e := (axes v hv).toLinearIsometryEquiv rfl
  let a := c - edge • turn v
  let Q : (ℝ × ℝ) ≃ᵐ Plane := ((MeasurableEquiv.finTwoArrow.symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans e.toMeasurableEquiv).trans (MeasurableEquiv.addLeft a)
  have he : frame c v = Q := by
    funext p
    change c + (p.1-edge) • turn v - p.2 • v =
      c - edge • turn v + (p.1 • turn v - p.2 • v)
    module
  rw [he]
  exact ⟨(measurePreserving_add_left volume a).comp (e.measurePreserving.comp
    ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm)),
    Q.measurableEmbedding⟩

def cut (c v : Plane) (K : Body) (a b d : ℝ) :=
  (frame c v '' (Ioc a b ×ˢ Ioc (0:ℝ) d)) \ K.pts

theorem cut_meas (c : Plane) (hv : ‖v‖ = 1) (K : Body) (a b d : ℝ) :
    MeasurableSet (cut c v K a b d) :=
  ((frame_volume c hv).2.measurableSet_image.mpr (measurableSet_Ioc.prod measurableSet_Ioc)).diff
    K.compact.isClosed.measurableSet

theorem cut_preimage (c : Plane) (hv : ‖v‖ = 1) (K : Body) (a b d : ℝ) :
    frame c v ⁻¹' cut c v K a b d = removed (frame c v ⁻¹' K.pts) a b d := by
  rw [cut,preimage_sdiff,preimage_image_eq _ (frame_volume c hv).2.injective]
  rfl

theorem cut_volume (c : Plane) (hv : ‖v‖ = 1) (K : Body) (a b d : ℝ) :
    volume (cut c v K a b d) =
      (volume.prod volume) (removed (frame c v ⁻¹' K.pts) a b d) := by
  rw [← (frame_volume c hv).1.measure_preimage (cut_meas c hv K a b d).nullMeasurableSet,
    cut_preimage c hv]

variable {n : ℕ} {R : Body} {K : ℕ → Body} {a b : ℝ}

theorem Frames.area (F : Frames n R K) (j : Fin n) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Ioo (0:ℝ) r, ∀ᶠ i in atTop,
      volume (cut (F.c j i) (F.v j i) (aligned (K i) R) a b d) =
        ENNReal.ofReal (∫ x in a..b, height (F.bodies j i) x) := by
  obtain ⟨r,hr,ht⟩ := (F.sections j).volume_removed ha hab hb
  refine ⟨r,hr,fun d hd => ?_⟩
  filter_upwards [F.support j,ht d hd] with i hv hi
  rw [cut_volume _ hv.2.1]
  exact hi

end Polygon.Capacity.Side
