import Polygon.CornerRatePerimeterMono
import Polygon.CornerRateConstructed

/-! A polygon with the sampled support numbers has perimeter equal
to the total mass of the corresponding finite measure. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology Tangential Erosion
open scoped Pointwise NNReal ENNReal

variable {K : Body}

lemma positive_support (h : (0 : Plane) ∈ interior K.pts) (θ : ℝ) : 0 < support K.pts θ := by
  obtain ⟨r,hr,hc⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hx : ray r θ ∈ closedBall (0:Plane) r := by
    rw [mem_closedBall,dist_zero_right,ray_norm hr.le]
  have he := (figure_body K).bound θ _ (hc hx)
  rw [Tangential.eval,sub_self,cos_zero,mul_one] at he
  exact hr.trans_le he

def meshBody (K : Body) (k : ℕ) : Body where
  pts := outer (meshSize k) K.pts
  compact := (figure_body K).mesh_compact k
  convex := by
    intro x hx y hy a b ha hb hab i
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq ?_
    rw [← add_mul,hab,one_mul]
  inside := K.inside.mono (interior_mono (path_subset_outer K.compact K.nonempty _))

lemma inside_mesh (K : Body) (k : ℕ) : K.pts ⊆ (meshBody K k).pts :=
  path_subset_outer K.compact K.nonempty _

lemma mesh_perimeter (h : (0 : Plane) ∈ interior K.pts) (k : ℕ) :
    Measure.hausdorffMeasure 1 (frontier (meshBody K k).pts) =
      ENNReal.ofReal (pairing (meshSize k) K.pts unitDisk) := by
  let n := meshSize k
  let g := support K.pts
  have hn : 3 ≤ n := mesh_three k
  have hw (i : Fin n) : 0 ≤ width g i :=
    width_nonneg K.compact K.nonempty (turn_mem hn) (turn_mem hn) _
  have hv (i : Fin n) : Measure.hausdorffMeasure 1 (wall g i) =
      ENNReal.ofReal (width g i) := wall_volume hn (support_periodic _) hw i
  have hm (i : Fin n) : MeasurableSet (wall g i) :=
    (shape_closed n g).measurableSet.inter
      (isClosed_eq (face (normal i)).continuous_of_finiteDimensional continuous_const).measurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint (Measure.hausdorffMeasure 1))
      (fun i : Fin n => wall g i)) :=
    fun _ _ hij => wall_aeDisjoint hn (fun i => positive_support h (normal i)) hij
  change Measure.hausdorffMeasure 1 (frontier (shape n g)) =
    ENNReal.ofReal (pairing n K.pts unitDisk)
  rw [frontier_shape,measure_iUnion₀ hd (fun i => (hm i).nullMeasurableSet),tsum_fintype]
  unfold pairing unitDisk
  simp_rw [unit_support,mul_one,hv]
  exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)).symm

theorem mesh_perimeter_limit (h : (0 : Plane) ∈ interior K.pts) :
    Tendsto (fun k => Measure.hausdorffMeasure 1 (frontier (meshBody K k).pts)) atTop
      (𝓝 (ENNReal.ofReal (crossArea K.pts unitDisk))) := by
  exact (ENNReal.tendsto_ofReal (pairing_limit (figure_body K) disk_figure)).congr
    fun k => (mesh_perimeter h k).symm

end Polygon.CornerRate
