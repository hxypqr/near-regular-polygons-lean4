import Polygon.Orbit
import Polygon.OrbitMetricGeneral

/-! # From a marked vertex slice to a Hausdorff comparison

A marked copy of the polygon is the convex hull of the vertices of the
regular polygon plus linear displacements. Group elements act on these
vertices by relabelling and orthogonal maps. The radius for the marking can be chosen independently of any spectral estimate.
-/

noncomputable section
namespace Polygon
namespace Orbit
open Set Metric
open scoped Pointwise

private theorem hull_fit {n : ℕ} (x y : Fin n → Plane) {d : ℝ}
    (h : ∀ i, dist (x i) (y i) ≤ d) :
    ∀ z ∈ convexHull ℝ (range x), ∃ z' ∈ convexHull ℝ (range y), dist z z' ≤ d := by
  have hi : convexHull ℝ (range x) ⊆ convexHull ℝ (range y) + closedBall (0:Plane) d := by
    refine convexHull_min ?_ ((convex_convexHull _ _).add (convex_closedBall _ _))
    rintro _ ⟨i,rfl⟩
    refine ⟨y i,subset_convexHull ℝ _ (mem_range_self _),x i-y i,?_,by abel_nf⟩
    simpa [dist_eq_norm] using h i
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := hi hz
  exact ⟨u,hu,by simpa [dist_eq_norm] using hv⟩

theorem hull_distance {n : ℕ} (x y : Fin n → Plane) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, dist (x i) (y i) ≤ d) :
    hausdorffDist (convexHull ℝ (range x)) (convexHull ℝ (range y)) ≤ d :=
  hausdorffDist_le_of_mem_dist hd (hull_fit x y h)
    (hull_fit y x (fun i => (dist_comm _ _).trans_le (h i)))

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {R : Body} {ρ : G →* (V →ₗ[ℝ] V)}

/-- A vertex marking with a finite symmetry action. The vertex action
induces the comparison of polygons in Hausdorff distance. -/
structure Marking (n : ℕ) (R : Body) (ρ : G →* (V →ₗ[ℝ] V)) where
  r : ℝ
  pos : 0 < r
  mark : Body → V
  L : Fin n → V →L[ℝ] Plane
  realize : ∀ P, NGon n P → gap P R < r →
    ∃ e : Plane ≃ᵢ Plane, e '' P.pts =
      convexHull ℝ (range fun i => vertex n i + L i (mark P))
  symmetry : ∀ g : G, ∃ (σ : Equiv.Perm (Fin n)) (u : Plane ≃ₗᵢ[ℝ] Plane),
    ∀ i x, u (vertex n i + L i x) = vertex n (σ i) + L (σ i) (ρ g x)

namespace Marking
variable (A : Marking n R ρ)

def vertices (x : V) (i : Fin n) := vertex n i + A.L i x
def hull (x : V) := convexHull ℝ (range (A.vertices x))
def bound := (∑ i, ‖A.L i‖) + 1

theorem bound_pos : 0 < A.bound := add_pos_of_nonneg_of_pos
  (Finset.sum_nonneg fun _ _ => norm_nonneg _) one_pos

theorem hull_action (g : G) (x : V) :
    ∃ e : Plane ≃ᵢ Plane, e '' A.hull x = A.hull (ρ g x) := by
  obtain ⟨σ,u,h⟩ := A.symmetry g
  refine ⟨u.toIsometryEquiv,?_⟩
  let f := u.toLinearEquiv.toLinearMap
  change f '' convexHull ℝ (range (A.vertices x)) = A.hull (ρ g x)
  rw [LinearMap.image_convexHull,← range_comp]
  have he : f ∘ A.vertices x = A.vertices (ρ g x) ∘ σ := funext (fun i => h i x)
  rw [he,range_comp,Equiv.range_eq_univ,image_univ]
  rfl

theorem hull_bound (x y : V) : hausdorffDist (A.hull x) (A.hull y) ≤ A.bound * ‖x-y‖ := by
  refine hull_distance _ _ (mul_nonneg A.bound_pos.le (norm_nonneg _)) ?_
  intro i
  rw [vertices,vertices,dist_add_left,dist_eq_norm,← map_sub]
  apply ((A.L i).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := fun j => ‖A.L j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)

theorem fit {P Q : Body} (hP : NGon n P) (hQ : NGon n Q)
    (hp : gap P R < A.r) (hq : gap Q R < A.r) (g : G) :
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) Q.pts ≤
      A.bound * ‖A.mark Q - ρ g (A.mark P)‖ := by
  obtain ⟨e,he⟩ := A.realize P hP hp
  obtain ⟨f,hf⟩ := A.realize Q hQ hq
  obtain ⟨u,hu⟩ := A.hull_action g (A.mark P)
  refine ⟨(e.trans u).trans f.symm,?_⟩
  rw [← hausdorffDist_image f.isometry]
  have h : f '' (((e.trans u).trans f.symm) '' P.pts) = u '' (e '' P.pts) := by
    simp [Set.image_image]
  rw [h,he,hf,hausdorffDist_comm]
  change hausdorffDist (A.hull (A.mark Q)) (u '' A.hull (A.mark P)) ≤ _
  rw [hu]
  exact A.hull_bound _ _

theorem congruent {P Q : Body} (hP : NGon n P) (hQ : NGon n Q)
    (hp : gap P R < A.r) (hq : gap Q R < A.r) (g : G)
    (hg : ρ g (A.mark Q) = A.mark P) : Congruent P Q := by
  obtain ⟨e,he⟩ := A.fit hP hQ hp hq g⁻¹
  have h : ρ g⁻¹ (A.mark P) = A.mark Q := by
    rw [← hg,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  rw [h,sub_self,norm_zero,mul_zero] at he
  exact congruent_of_fit he

end Marking
end Orbit
end Polygon
