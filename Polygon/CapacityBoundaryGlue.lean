import Polygon.CapacityFrameDerivative

/-! Gluing on a closed convex domain. The values need agree only
on the topological boundary. No differentiability at a corner is used. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric Filter
open scoped Topology NNReal RealInnerProductSpace

lemma boundary_point {K : Body} {x y : Plane} (hx : x ∈ K.pts) (hy : y ∉ K.pts) :
    ∃ z ∈ frontier K.pts, z ∈ segment ℝ x y := by
  by_contra! h
  have hi (p : Plane) (hp : p ∈ segment ℝ x y) (hK : p ∈ K.pts) : p ∈ interior K.pts := by
    by_contra hh
    exact h p ⟨subset_closure hK,hh⟩ hp
  have hsub : segment ℝ x y ⊆ interior K.pts ∪ K.ptsᶜ := by
    intro p hp
    by_cases hm : p ∈ K.pts
    · exact Or.inl (hi p hp hm)
    exact Or.inr hm
  obtain ⟨z,_,hz,hz'⟩ := (convex_segment x y).isPreconnected _ _ isOpen_interior
    K.compact.isClosed.isOpen_compl hsub
    ⟨x,left_mem_segment ..,hi x (left_mem_segment ..) hx⟩ ⟨y,right_mem_segment ..,hy⟩
  exact hz' (interior_subset hz)

lemma glue_on {K : Body} {u v : Plane → ℝ} {C D : ℝ≥0}
    (hu : LipschitzOnWith C u K.pts) (hv : LipschitzOnWith D v (interior K.pts)ᶜ)
    (he : EqOn u v (frontier K.pts)) :
    ∃ l : Plane → ℝ, LipschitzWith (max C D) l ∧ EqOn l u K.pts ∧ EqOn l v K.ptsᶜ := by
  classical
  have hu' := hu.weaken (le_max_left C D)
  have hv' := hv.weaken (le_max_right C D)
  have h (x y : Plane) (hx : x ∈ K.pts) (hy : y ∉ K.pts) :
      dist (u x) (v y) ≤ ↑(max C D) * dist x y := by
    obtain ⟨z,hz,hs⟩ := boundary_point hx hy
    have hzK : z ∈ K.pts := K.compact.isClosed.closure_subset hz.1
    rw [← dist_add_dist_of_mem_segment hs,mul_add]
    refine (dist_triangle _ (u z) _).trans (add_le_add (hu'.dist_le_mul x hx z hzK) ?_)
    rw [he hz]
    exact hv'.dist_le_mul z hz.2 y (fun hi => hy (interior_subset hi))
  refine ⟨K.pts.piecewise u v,?_,fun _ hx => piecewise_eq_of_mem _ _ _ hx,
    fun _ hx => piecewise_eq_of_notMem _ _ _ hx⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ K.pts <;> by_cases hy : y ∈ K.pts <;> simp only [piecewise,hx,hy,if_true,if_false]
  · exact hu'.dist_le_mul x hx y hy
  · exact h x y hx hy
  · rw [dist_comm,dist_comm x y]
    exact h y x hy hx
  exact hv'.dist_le_mul x (fun hi => hx (interior_subset hi)) y (fun hi => hy (interior_subset hi))

lemma coord_lip (c : Plane) {v : Plane} (hv : ‖v‖ = 1) : LipschitzWith 1 (axialCoord c v) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [axialCoord,axialCoord,dist_eq_norm_sub,add_sub_add_left_eq_sub,← inner_sub_right,
    sub_sub_sub_cancel_right,dist_eq_norm_sub,NNReal.coe_one]
  simpa only [turn_one hv] using norm_inner_le_norm (𝕜 := ℝ) (turn v) (p-q)

lemma lip_product_compact (K : Body) {u v : Plane → ℝ} {C D : ℝ≥0}
    (hu : LipschitzWith C u) (hv : LipschitzWith D v) :
    ∃ M, LipschitzOnWith M (fun p => u p * v p) K.pts := by
  obtain ⟨U,hU⟩ := K.compact.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨V,hV⟩ := K.compact.exists_bound_of_continuousOn hv.continuous.continuousOn
  refine ⟨(V * C + U * D).toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  rw [add_mul,mul_assoc,mul_assoc U,dist_eq_norm_sub (u x * v x),
    show u x * v x - u y * v y = v x * (u x - u y) + u y * (v x - v y) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,← dist_eq_norm_sub,← dist_eq_norm_sub]
  exact add_le_add (mul_le_mul (hV _ hx) (hu.dist_le_mul _ _) dist_nonneg
    ((norm_nonneg _).trans (hV _ hx))) (mul_le_mul (hU _ hy) (hv.dist_le_mul _ _)
      dist_nonneg ((norm_nonneg _).trans (hU _ hy)))

end Polygon.Capacity.Side
