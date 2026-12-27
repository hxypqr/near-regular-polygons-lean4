import Polygon.CornerRateHelly

/-! Addition for arbitrary closed convex figures represented by a
common set of supporting directions in the plane. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X Y : Set Plane} {T : Set ℝ}

lemma sum_by_normals (hx : Figure X) (hy : Figure Y)
    (hX : normalOuter T X = X) (hY : normalOuter T Y = Y)
    (z : Plane) (hz : ∀ θ ∈ T, face θ z ≤ support X θ + support Y θ) : z ∈ X + Y := by
  obtain ⟨R,hR⟩ := (hx.compact.union (hy.compact.image (show Continuous (fun p => z-p)
    from by fun_prop))).isBounded.subset_closedBall 0
  let B := closedBall (0 : Plane) R
  have hB (x) (h : x ∈ X) : x ∈ B := hR (Or.inl h)
  have hB' (y) (h : y ∈ Y) : z-y ∈ B := hR (Or.inr ⟨y,h,rfl⟩)
  let f (b : Bool) (i : T) := if b then
      B ∩ {p | face i.val p ≤ support X i.val}
    else B ∩ {p | face i.val z - support Y i.val ≤ face i.val p}
  have hc (b i) : Convex ℝ (f b i) := by
    cases b
    · exact (convex_closedBall _ _).inter (convex_halfSpace_ge (face i.val).isLinear _)
    · exact (convex_closedBall _ _).inter (convex_halfSpace_le (face i.val).isLinear _)
  have hk (b i) : IsCompact (f b i) := by
    have h := (face i.val).continuous_of_finiteDimensional
    cases b
    · exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const h)
    · exact (isCompact_closedBall _ _).inter_right (isClosed_le h continuous_const)
  have h₁ (x) (h : x ∈ X) (j : T) : x ∈ f true j :=
    ⟨hB x h,hx.bound _ _ h⟩
  have h₂ (y) (h : y ∈ Y) (j : T) : z-y ∈ f false j := by
    refine ⟨hB' y h,?_⟩
    change face j.val z - support Y j.val ≤ face j.val (z-y)
    rw [map_sub]
    exact sub_le_sub_left (hy.bound _ _ h) _
  have hs (b : Bool) (i : T) : ∃ p ∈ f b i, ∀ j, p ∈ f (!b) j := by
    cases b
    · obtain ⟨x,hx',he,_⟩ := support_max hx.compact hx.nonempty i.val
      exact ⟨x,⟨hB x hx',(sub_le_iff_le_add.mpr (hz _ i.property)).trans_eq he.symm⟩,h₁ _ hx'⟩
    obtain ⟨y,hy',he,_⟩ := support_max hy.compact hy.nonempty i.val
    refine ⟨z-y,⟨hB' y hy',?_⟩,h₂ _ hy'⟩
    change face i.val (z-y) ≤ support X i.val
    rw [map_sub,he]
    exact sub_le_iff_le_add.mpr (hz _ i.property)
  obtain ⟨p,hp⟩ := triple_helly f hc hk hs (by
    rintro (_|_)
    · exact ⟨_,h₂ _ hy.nonempty.some_mem⟩
    · exact ⟨_,h₁ _ hx.nonempty.some_mem⟩)
  apply Set.mem_add.mpr
  refine ⟨p,?_,z-p,?_,add_sub_cancel _ _⟩
  · rw [← hX]
    exact fun t ht => (hp true ⟨t,ht⟩).2
  rw [← hY]
  intro t ht
  rw [map_sub]
  exact sub_le_comm.mp ((hp false ⟨t,ht⟩).2 : face t z - support Y t ≤ face t p)

end Polygon.CornerRate
