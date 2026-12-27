import Polygon.TailArcPerimeterHull

/-! # Matching closed bodies under a homeomorphism by their frontiers -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open Set

private lemma inside_subset {s t : Set Plane} (ht : IsClosed t)
    (hp : IsPreconnected (interior s)) (he : frontier s = frontier t)
    (hs₀ : 0 ∈ interior s) (ht₀ : 0 ∈ interior t) : interior s ⊆ interior t := by
  have hcov : interior s ⊆ interior t ∪ tᶜ := by
    intro x hx
    by_cases hi : x ∈ interior t
    · exact Or.inl hi
    right
    intro h
    have hf : x ∈ frontier t := ⟨subset_closure h,hi⟩
    rw [← he] at hf
    exact hf.2 hx
  have hd : Disjoint (interior t) tᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (interior_subset hx)
  exact (hp.subset_or_subset isOpen_interior ht.isOpen_compl hd hcov).resolve_right
    (fun h => h hs₀ (interior_subset ht₀))

theorem body_of_frontier {R K : Body} (H : Plane ≃ₜ Plane)
    (h₀ : H 0 = 0) (hr : 0 ∈ interior R.pts) (hk : 0 ∈ interior K.pts)
    (he : H '' frontier R.pts = frontier K.pts) : H '' R.pts = K.pts := by
  have hc : IsClosed (H '' R.pts) := (R.compact.image H.continuous).isClosed
  have hr' : 0 ∈ interior (H '' R.pts) := by
    rw [← H.image_interior]
    exact ⟨0,hr,h₀⟩
  have hp : IsPreconnected (interior (H '' R.pts)) := by
    rw [← H.image_interior]
    exact H.isPreconnected_image.mpr R.convex.interior.isPreconnected
  rw [H.image_frontier] at he
  have hi : interior (H '' R.pts) = interior K.pts :=
    Subset.antisymm (inside_subset K.compact.isClosed hp he hr' hk)
      (inside_subset hc K.convex.interior.isPreconnected he.symm hk hr')
  have heq (s : Set Plane) (hs : IsClosed s) : s = frontier s ∪ interior s := by
    rw [frontier,hs.closure_eq,sdiff_union_of_subset interior_subset]
  calc
    _ = frontier (H '' R.pts) ∪ interior (H '' R.pts) := heq _ hc
    _ = _ := by rw [he,hi,← heq K.pts K.compact.isClosed]

lemma center_mem {n : ℕ} [NeZero n] {v : Fin n → Plane}
    (h : Tail.Fan.OrientedHull v) : 0 ∈ interior (convexHull ℝ (range v)) :=
  (h.interior_iff _).mpr (fun i => by rw [map_zero]; exact zero_lt_one)

end OrbitFactor.Quad.Physical
end Polygon
