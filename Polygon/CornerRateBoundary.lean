import Polygon.CornerRateTranslate
import Polygon.CornerRateSector

/-! Boundary lengths measured by one-dimensional Hausdorff measure.
Each supporting line is parametrized isometrically and different
sides have negligible intersections. -/

noncomputable section
namespace Polygon.CornerRate
open Set Tangential Real MeasureTheory Filter Topology

variable {n : ℕ} {h : ℝ → ℝ}

def wall (h : ℝ → ℝ) (i : Fin n) :=
  {x ∈ shape n h | face (normal i) x = h (normal i)}

theorem frontier_shape (n : ℕ) (h : ℝ → ℝ) :
    frontier (shape n h) = ⋃ i : Fin n, wall h i := by
  have hc : IsClosed (shape n h) := by
    rw [shape,setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (face (normal i)).continuous_of_finiteDimensional continuous_const
  ext x
  rw [frontier,hc.closure_eq,Set.mem_sdiff,mem_iUnion]
  constructor
  · rintro ⟨hx,hn⟩
    by_contra! hbad
    have he (i : Fin n) : face (normal i) x < h (normal i) :=
      lt_of_le_of_ne (hx i) (fun h' => hbad i ⟨hx,h'⟩)
    apply hn
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ y in 𝓝 x, ∀ i : Fin n, face (normal i) y ≤ h (normal i)
    rw [eventually_all]
    intro i
    exact ((face (normal i)).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (he i))).mono fun _ hy => hy.le
  · rintro ⟨i,hx,hface⟩
    refine ⟨hx,fun hi => ?_⟩
    have hs : Function.Surjective (face (normal i)) :=
      fun t => ⟨ray t (normal i),by rw [Tangential.eval,sub_self,cos_zero,mul_one]⟩
    have hm : MapsTo (face (normal i)) (shape n h) (Iic (h (normal i))) := fun _ hy => hy i
    have hm' := ((face _).isOpenMap_of_finiteDimensional hs).mapsTo_interior hm hi
    rw [hface,interior_Iic] at hm'
    exact lt_irrefl (h (normal i)) hm'

lemma frame_dist (θ : ℝ) {x y : Plane} (h : face θ x = face θ y) :
    dist x y = dist (tangent θ x) (tangent θ y) := by
  have he := frame_norm θ (x-y)
  rw [map_sub,map_sub,h,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rw [dist_eq_norm,Real.dist_eq]
  exact le_antisymm
    (le_of_sq_le_sq (by rw [sq_abs,he]) (abs_nonneg _))
    (le_of_sq_le_sq (by rw [sq_abs,he]) (norm_nonneg _))

lemma wall_volume (hn : 3 ≤ n) (hh : Function.Periodic h (2*π))
    (hw : ∀ i : Fin n, 0 ≤ width h i) (i : Fin n) :
    Measure.hausdorffMeasure 1 (wall h i) = ENNReal.ofReal (width h i) := by
  choose f hf ht using (fun t => coords_exists (normal i) (h (normal i)) t)
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [frame_dist (normal i) ((hf x).trans (hf y).symm),ht,ht]
  have he : wall h i = f '' Icc (-leftEnd h i) (rightEnd h i) := by
    ext x
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨tangent (normal i) x,(side_iff hn hh hw i x he).mp hx,?_⟩
      rw [← dist_eq_zero,frame_dist (normal i) ((hf _).trans he.symm),ht,dist_self]
    · rintro ⟨t,ht',rfl⟩
      exact ⟨(side_iff hn hh hw i _ (hf t)).mpr (by rw [ht]; exact ht'),hf t⟩
  rw [he,hi.hausdorffMeasure_image (Or.inl zero_le_one),hausdorffMeasure_real,Real.volume_Icc,
    width_eq,sub_neg_eq_add,add_comm]

lemma wall_aeDisjoint (hn : 3 ≤ n) (hp : ∀ i : Fin n, 0 < h (normal i))
    {i j : Fin n} (hij : i ≠ j) :
    AEDisjoint (Measure.hausdorffMeasure 1) (wall h i) (wall h j) := by
  haveI := Measure.nullSingletonClass_hausdorff Plane zero_lt_one
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  by_contra hne
  have h₁ := hx.1.2
  have h₂ := hy.1.2
  have h₃ := hx.2.2
  have h₄ := hy.2.2
  have ht : tangent (normal i) x ≠ tangent (normal i) y := by
    intro he
    have hd := frame_dist (normal i) (h₁.trans h₂.symm)
    rw [he,dist_self] at hd
    exact hne (dist_eq_zero.mp hd)
  let d := normal j - normal i
  have hturn (z : Plane) : face (normal j) z =
      tangent (normal i) z * sin d + face (normal i) z * cos d := by
    rw [← turn_right,show normal i+d = normal j by unfold d; ring]
  rw [hturn,h₁] at h₃
  rw [hturn,h₂] at h₄
  have hs : sin d = 0 := (mul_eq_zero.mp (show (tangent (normal i) x -
      tangent (normal i) y)*sin d = 0 by linarith only [h₃,h₄])).resolve_left (sub_ne_zero.mpr ht)
  rw [hs,mul_zero,zero_add] at h₃
  apply hij
  refine score_inj hn hp ?_
  apply LinearMap.ext
  intro z
  rw [score_def,score_def,div_eq_div_iff (hp i).ne' (hp j).ne',hturn,hs,mul_zero,zero_add,← h₃]
  ring

theorem regular_perimeter (hn : 3 ≤ n) {K : Body} (hK : Regular n K) :
    perimeter K = (n:ℝ) := by
  have hw (i : Fin n) : Measure.hausdorffMeasure 1 (wall (base n) i) = 1 := by
    rw [wall_volume hn (fun _ => rfl) (fun j => by rw [width_base hn]; norm_num),width_base hn]
    norm_num
  have hm (i : Fin n) : MeasurableSet (wall (base n) i) := by
    have hc : IsClosed (shape n (base n)) := (regular_shape hn hK) ▸ K.compact.isClosed
    exact hc.measurableSet.inter
      (isClosed_eq (face (normal i)).continuous_of_finiteDimensional continuous_const).measurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint (Measure.hausdorffMeasure 1))
      (fun i : Fin n => wall (base n) i)) :=
    fun _ _ hij => wall_aeDisjoint hn (fun _ => (geom hn).2.2.2) hij
  rw [perimeter,regular_shape hn hK]
  change (Measure.hausdorffMeasure 1).real (frontier (shape n (base n))) = _
  rw [frontier_shape,Measure.real_def,measure_iUnion₀ hd
    (fun i => (hm i).nullMeasurableSet),tsum_fintype]
  simp [hw]

end Polygon.CornerRate
