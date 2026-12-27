import Polygon.Registration

/-! Rigid motions preserve the vertex count. Hausdorff approximation of
listed vertices implies the same approximation of the corresponding hulls. -/
noncomputable section
namespace Polygon
open Set Metric Filter Topology
open scoped Pointwise

def place (K : Body) (e : Plane ≃ᵢ Plane) : Body where
  pts := e '' K.pts
  compact := K.compact.image e.continuous
  convex := K.convex.affine_image e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  inside := by
    change (interior (e.toHomeomorph '' K.pts)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact K.inside.image _

theorem place_extreme (K : Body) (e : Plane ≃ᵢ Plane) :
    (place K e).pts.extremePoints ℝ = e '' K.pts.extremePoints ℝ := by
  have h (x y : Plane) : e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    image_openSegment ℝ e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap _ _
  change (e '' K.pts).extremePoints ℝ = _
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [e.injective.mem_set_image]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨e.injective.mem_set_image.mp ha,?_⟩
    intro x hx y hy hs
    apply e.injective
    apply hb (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [← h]
    exact mem_image_of_mem _ hs
  · rintro ⟨ha,hb⟩
    refine ⟨mem_image_of_mem _ ha,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hs
    rw [← h,e.injective.mem_set_image] at hs
    exact congrArg e (hb hx hy hs)

theorem NGon.place_body {K : Body} {n : ℕ} (h : NGon n K) (e : Plane ≃ᵢ Plane) :
    NGon n (place K e) := by
  unfold NGon
  rw [place_extreme,ncard_image_of_injective _ e.injective]
  exact ⟨h.1.image _,h.2⟩

theorem place_cancel (K : Body) (e : Plane ≃ᵢ Plane) :
    e '' (place K e.symm).pts = K.pts := by
  change e '' (e.symm '' K.pts) = _
  rw [Set.image_image]
  simp

theorem hull_bound {ι : Type} (v w : ι → Plane) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i, dist (v i) (w i) ≤ ε) :
    hausdorffDist (convexHull ℝ (range v)) (convexHull ℝ (range w)) ≤ ε := by
  have near (a b : ι → Plane) (hh : ∀ i, dist (a i) (b i) ≤ ε) :
      ∀ x ∈ convexHull ℝ (range a), ∃ y ∈ convexHull ℝ (range b), dist x y ≤ ε := by
    have hs : convexHull ℝ (range a) ⊆ convexHull ℝ (range b) + closedBall (0 : Plane) ε := by
      apply convexHull_min _ ((convex_convexHull ℝ _).add (convex_closedBall _ _))
      rintro _ ⟨i,rfl⟩
      refine ⟨b i, subset_convexHull ℝ _ (mem_range_self _), a i - b i,?_,by change b i + (a i - b i) = a i; rw [add_comm,sub_add_cancel]⟩
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact hh i
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := hs hx
    refine ⟨y,hy,?_⟩
    simpa [dist_eq_norm,mem_closedBall] using hz
  exact hausdorffDist_le_of_mem_dist he (near v w h)
    (near w v fun i => (dist_comm _ _).trans_le (h i))

end Polygon
