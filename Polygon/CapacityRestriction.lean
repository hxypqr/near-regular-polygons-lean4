import Polygon.CapacityConcreteEdge

/-! Restriction of ambient vector fields to the inner body. The
weak gradient of every inner Dirichlet vector is fixed by this
restriction. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Side Clusters OrbitMark
open scoped Topology NNReal

variable {A K Q : Body} [CompactSpace A.pts]

structure Restriction (K : Body) where
  op : Strict.Vector →L[ℝ] Strict.Vector
  bound : ‖op‖ ≤ 1
  acts : ∀ v, ∀ᵐ p ∂volume, op v p = K.pts.indicator v p

theorem restriction (K : Body) : Nonempty (Restriction K) := by
  let f := K.pts.indicator (fun _ => (1 : ℝ))
  have hm : Measurable f := measurable_const.indicator K.compact.measurableSet
  have h (x) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ K.pts <;> simp [f,hx]
  obtain ⟨T,hT,he⟩ := scalar_mul Plane hm zero_le_one h
  refine ⟨⟨T,hT,?_⟩⟩
  intro v
  filter_upwards [he v] with p hp
  by_cases hx : p ∈ K.pts <;> simp [hp,f,hx]

omit [CompactSpace A.pts] in
theorem Restriction.fixes (M : Restriction K) {w : space A} (hw : w ∈ domain A K) :
    M.op w.val = w.val := by
  apply Lp.ext
  have hz : (inclusion A w,w.val) ∈ Strict.H0 K := hw
  filter_upwards [M.acts w.val,Strict.vanish_grad hz] with x hx hy
  rw [hx]
  by_cases h : x ∈ K.pts
  · exact indicator_of_mem h _
  exact (indicator_of_notMem h _).trans (hy (fun hi => h (interior_subset hi))).symm

theorem Restriction.principal (M : Restriction K) (D : Factory A)
    {s : Set Plane} {u : C(A.pts,ℝ)} {w : space A}
    (hw : w ∈ domain A Q)
    (hs : ∀ x ∈ interior Q.pts, x ∉ K.pts → x ∉ s → u (D.e x) = 0) :
    Principal D.e s u w.val (M.op (D.T (u^2) w.val)) := by
  have hz : (inclusion A w,w.val) ∈ Strict.H0 Q := hw
  filter_upwards [M.acts (D.T (u^2) w.val),D.pointwise (u^2) w.val,Strict.vanish_grad hz]
    with x hx ht hy
  by_cases h : x ∈ K.pts
  · exact ⟨u (D.e x),by rw [hx,indicator_of_mem h,ht,ContinuousMap.pow_apply],
      fun _ _ => le_rfl⟩
  refine ⟨0,by rw [hx,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0),zero_smul],?_⟩
  intro hx' hw'
  have hi : x ∈ interior Q.pts := by
    by_contra hi
    exact hw' (hy hi)
  rw [hs x hi h hx']

end Polygon.Capacity.Dirichlet
