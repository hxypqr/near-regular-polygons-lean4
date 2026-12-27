import Polygon.CornerRateMeshPerimeter

/-! The nested polygons eventually lie inside each fixed enlargement
about an interior point. Their Hausdorff perimeters are squeezed
between the original perimeter and that of the enlargement. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion
open scoped Pointwise NNReal ENNReal

variable {K : Body} {a : ℝ}

lemma in_dilation (h : (0 : Plane) ∈ interior K.pts) (ha : 1 < a) :
    K.pts ⊆ interior (a • K.pts) := by
  have hp := zero_lt_one.trans ha
  intro x hx
  have he : a⁻¹ • x ∈ interior K.pts := by
    simpa using K.convex.combo_interior_self_mem_interior h hx
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)) (inv_nonneg.mpr hp.le) (sub_add_cancel _ _)
  have hi : a • interior K.pts = interior (a • K.pts) :=
    (Homeomorph.smulOfNeZero a hp.ne').image_interior _
  rw [← hi]
  exact Set.mem_smul_set.mpr ⟨_,he,smul_inv_smul₀ hp.ne' _⟩

lemma mesh_in_dilation (h : (0 : Plane) ∈ interior K.pts) (ha : 1 < a) :
    ∀ᶠ k in atTop, (meshBody K k).pts ⊆ a • K.pts := by
  let U := interior (a • K.pts)
  have hm : Antitone (fun k => (meshBody K k).pts) := mesh_decreasing K.pts
  suffices ∃ k, (meshBody K k).pts ⊆ U by
    obtain ⟨k,hk⟩ := this
    exact (eventually_ge_atTop k).mono fun _ hl => (hm hl).trans (hk.trans interior_subset)
  by_contra! hn
  let V := fun k => (meshBody K k).pts \ U
  have hc (k) : IsCompact (V k) := (meshBody K k).compact.diff isOpen_interior
  have hne (k) : (V k).Nonempty := Set.not_subset.mp (hn k)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
    (fun k => fun _ hy => ⟨hm (Nat.le_succ k) hy.1,hy.2⟩)
    hne (hc _) (fun k => (hc k).isClosed)
  have hxK : x ∈ K.pts := by
    rw [← (figure_body K).mesh_inter]
    exact mem_iInter.mpr fun k => (mem_iInter.mp hx k).1
  exact (mem_iInter.mp hx 0).2 (in_dilation h ha hxK)

lemma perimeter_scale (K : Body) (ha : 0 < a) :
    Measure.hausdorffMeasure 1 (frontier (a • K.pts)) =
      ENNReal.ofReal a * Measure.hausdorffMeasure 1 (frontier K.pts) := by
  have he : a • frontier K.pts = frontier (a • K.pts) :=
    (Homeomorph.smulOfNeZero a ha.ne').image_frontier _
  rw [← he,Measure.hausdorffMeasure_smul₀ zero_le_one ha.ne',NNReal.rpow_one]
  have h : (‖a‖₊ : ℝ≥0∞) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_coe_nnreal,coe_nnnorm,Real.norm_of_nonneg ha.le]
  rw [ENNReal.smul_def,h]
  rfl

lemma perimeter_limit_eq (h : (0 : Plane) ∈ interior K.pts) :
    ENNReal.ofReal (crossArea K.pts unitDisk) =
      Measure.hausdorffMeasure 1 (frontier K.pts) := by
  have hl := mesh_perimeter_limit h
  refine le_antisymm ?_ (ge_of_tendsto hl (Eventually.of_forall fun k =>
    hausdorff_perimeter_mono (meshBody K k).compact (inside_mesh K k)))
  have ht := ENNReal.Tendsto.mul_const (b:=Measure.hausdorffMeasure 1 (frontier K.pts))
    (ENNReal.tendsto_ofReal (step_lim.const_add 1)) (by left; norm_num)
  rw [add_zero,ENNReal.ofReal_one,one_mul] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun k => ?_
  have ha : 1 < 1+step k := lt_add_of_pos_right _ (step_pos k)
  rw [← perimeter_scale K (zero_lt_one.trans ha)]
  exact le_of_tendsto hl ((mesh_in_dilation h ha).mono fun _ hs =>
    hausdorff_perimeter_mono (K.compact.smul _) hs)

end Polygon.CornerRate
