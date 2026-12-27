import Polygon.BridgeFourDirection

/-! # Surface measure and axial caps in dimension three -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

abbrev Unit := sphere (0 : Space) 1
def surface : Measure Unit := (volume : Measure Space).toSphere
instance surface_finite : IsFiniteMeasure surface := by unfold surface; infer_instance

lemma dim : Module.finrank ℝ Space = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,Module.finrank_prod]
  simp [Plane]

def axial : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).toContinuousLinearMap

def latitude (u : Unit) := axial u.val

lemma latitude_cont : Continuous latitude := axial.continuous.comp continuous_subtype_val

lemma axis_square (z : Space) : ‖z‖^2 = (axial z)^2 + ‖z.ofLp.2‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  rfl

lemma latitude_mem (u : Unit) : latitude u ∈ Icc (-1:ℝ) 1 := by
  have he : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hb := axis_square u.val
  rw [he] at hb
  unfold latitude
  constructor <;> nlinarith [sq_nonneg ‖u.val.ofLp.2‖]

def act (Q : Space ≃ₗᵢ[ℝ] Space) (u : Unit) : Unit :=
  ⟨Q u.val,mem_sphere_zero_iff_norm.mpr ((Q.norm_map _).trans
    (mem_sphere_zero_iff_norm.mp u.property))⟩

lemma act_preserving (Q : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving (act Q) surface surface := by
  have hc : Continuous (act Q) :=
    (Q.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hc.measurable,Measure.ext fun A hA => ?_⟩
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (act Q ⁻¹' A)) =
      Q ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
    ext z
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨act Q u,hu,rfl⟩,(map_smul Q r u.val).symm⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,h⟩
      refine ⟨r,hr,_,⟨act Q.symm u,?_,rfl⟩,Q.injective ?_⟩
      · change act Q (act Q.symm u) ∈ A
        rw [show act Q (act Q.symm u) = u from Subtype.ext (Q.apply_symm_apply u.val)]
        exact hu
      · simp only [act,map_smul,Q.apply_symm_apply,h]
  rw [Measure.map_apply hc.measurable hA,surface,Measure.toSphere_apply' _ (hc.measurable hA),
    Measure.toSphere_apply' _ hA,he]
  congr 1
  exact Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding _

def cone (t : ℝ) : Set Space := {z | ‖z‖ < 1 ∧ t*‖z‖ < axial z}

lemma cone_open (t : ℝ) : IsOpen (cone t) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm) axial.continuous)

lemma cap_cone (t : ℝ) :
    Ioo (0:ℝ) 1 • (Subtype.val '' {u : Unit | t < latitude u}) = cone t := by
  ext z
  rw [Set.mem_smul]
  constructor
  · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
    have he : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    change t < axial u.val at hu
    rw [cone,mem_setOf, norm_smul,he,mul_one,Real.norm_of_nonneg hr.1.le,map_smul,smul_eq_mul]
    exact ⟨hr.2,by rw [mul_comm]; exact mul_lt_mul_of_pos_left hu hr.1⟩
  · rintro ⟨hz,h⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by intro e; simp [e] at h)
    let u : Unit := ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])⟩
    refine ⟨‖z‖,⟨hn,hz⟩,_,⟨u,?_,rfl⟩,smul_inv_smul₀ hn.ne' z⟩
    change t < axial (‖z‖⁻¹ • z)
    rw [map_smul,smul_eq_mul,← div_eq_inv_mul,lt_div_iff₀ hn]
    exact h

lemma cap_measure (t : ℝ) :
    surface.real {u : Unit | t < latitude u} = 3 * volume.real (cone t) := by
  rw [Measure.real_def,surface,Measure.toSphere_apply' _
    (isOpen_lt continuous_const latitude_cont).measurableSet,cap_cone,dim,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,Measure.real_def]
  norm_num

end Polygon.Hinge.Tent.FourBridge.Spherical
