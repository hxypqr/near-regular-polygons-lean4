import Polygon.Basic

/-! # An averaged projected width, invariant under rigid motions -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Set Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

def spanAt (P : Body) (u : Plane) :=
  sSup ((fun z : Plane × Plane => ⟪u,z.1-z.2⟫) '' (P.pts ×ˢ P.pts))

lemma span_achieved (P : Body) (u : Plane) :
    ∃ x ∈ P.pts, ∃ y ∈ P.pts, spanAt P u = ⟪u,x-y⟫ ∧
      ∀ p ∈ P.pts, ∀ q ∈ P.pts, ⟪u,p-q⟫ ≤ spanAt P u := by
  let f := fun z : Plane × Plane => ⟪u,z.1-z.2⟫
  obtain ⟨z,hz,h⟩ := (P.compact.prod P.compact).exists_isMaxOn
    (P.nonempty.prod P.nonempty) (show Continuous f by unfold f; fun_prop).continuousOn
  have hh : IsGreatest (f '' (P.pts ×ˢ P.pts)) (f z) := by
    refine ⟨mem_image_of_mem f hz,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact h hw
  have hs : spanAt P u = f z := hh.csSup_eq
  refine ⟨z.1,hz.1,z.2,hz.2,hs,fun x hx y hy => ?_⟩
  rw [hs]
  exact h (show (x,y) ∈ P.pts ×ˢ P.pts from ⟨hx,hy⟩)

lemma span_le {P : Body} {x y : Plane} (hx : x ∈ P.pts) (hy : y ∈ P.pts) (u : Plane) :
    ⟪u,x-y⟫ ≤ spanAt P u := by
  obtain ⟨_,_,_,_,_,h⟩ := span_achieved P u
  exact h _ hx _ hy

lemma span_continuous (P : Body) : Continuous (spanAt P) := by
  obtain ⟨C,hC⟩ := (P.compact.prod P.compact).exists_bound_of_continuousOn
    (f:=fun z : Plane × Plane => z.1-z.2) (by fun_prop)
  have aux (u v : Plane) : spanAt P u - spanAt P v ≤ C.toNNReal * dist u v := by
    obtain ⟨x,hx,y,hy,he,_⟩ := span_achieved P u
    rw [he,dist_eq_norm,mul_comm]
    refine (sub_le_sub_left (span_le hx hy v) _).trans ?_
    rw [← inner_sub_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((hC (x,y) ⟨hx,hy⟩).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))
  apply LipschitzWith.continuous (K:=C.toNNReal)
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨aux u v,by rw [dist_comm]; exact aux v u⟩

lemma rotate_span (P : Body) (R : ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) :
    (∫ u in closedBall (0:Plane) R, spanAt P (L u)) =
      ∫ u in closedBall (0:Plane) R, spanAt P u := by
  let S := closedBall (0:Plane) R
  have h := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (S.indicator (spanAt P))
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) h
  have he : L u ∈ S ↔ u ∈ S := by simp [S,mem_closedBall]
  by_cases hu : u ∈ S
  · exact (indicator_of_mem hu _).trans (indicator_of_mem (he.mpr hu) _).symm
  exact (indicator_of_notMem hu _).trans (indicator_of_notMem (mt he.mp hu) _).symm

lemma span_compare {P K : Body} (e : Plane ≃ᵢ Plane) {δ : ℝ}
    (hd : hausdorffDist (e '' P.pts) K.pts < δ) (u : Plane) :
    spanAt P (e.toRealLinearIsometryEquiv.symm u) - spanAt K u ≤ 2 * ‖u‖ * δ := by
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    K.nonempty (P.compact.image e.continuous).isBounded K.compact.isBounded
  obtain ⟨x,hx,y,hy,he,_⟩ := span_achieved P (e.toRealLinearIsometryEquiv.symm u)
  obtain ⟨p,hp,hpx⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem e hx) hd fin
  obtain ⟨q,hq,hqy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem e hy) hd fin
  rw [he,← e.toRealLinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_sub_sub_cancel_right]
  refine (sub_le_sub_left (span_le hp hq u) _).trans ?_
  rw [← inner_sub_right,show e x - e y - (p-q) = e x-p-(e y-q) by abel]
  rw [dist_eq_norm] at hpx hqy
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hpx.le hqy.le)) (norm_nonneg _)).trans_eq (by ring))

end Polygon.Sharp.Truncate
