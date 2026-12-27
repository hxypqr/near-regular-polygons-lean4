import Polygon.OrbitSquareMapExtension
import Polygon.OrbitSquareMapInterior

/-! # Boundary correspondence for the bilinear square map -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Tail.Fan Filter Topology Set
open scoped NNReal

lemma axis_vertex (i : Fin 4) :
    axis₁ (vertex 4 i) = (signs i).1 ∧ axis₂ (vertex 4 i) = (signs i).2 := by
  have h := transform 0 i
  have hc : cross 0 = 0 := by ext j; fin_cases j <;> simp [cross,u,v,coord,frame]
  simp only [displaced,map_zero,add_zero,hc,smul_zero] at h
  rw [h]
  simp [colA,colB,l,a,b,z,coord,axis₁_frame,axis₂_frame]

lemma map_vertex {x : Slice} (hx : ∀ i : Fin 4,
    displaced x i = bilinear x (signs i).1 (signs i).2) (i : Fin 4) :
    mapSquare x (vertex 4 i) = displaced x i := by
  rw [mapSquare,(axis_vertex i).1,(axis_vertex i).2,hx]

lemma edge_constant (i : Fin 4) :
    axis₁ (vertex 4 i) = axis₁ (vertex 4 (i+1)) ∨
    axis₂ (vertex 4 i) = axis₂ (vertex 4 (i+1)) := by
  rw [(axis_vertex i).1,(axis_vertex (i+1)).1,(axis_vertex i).2,(axis_vertex (i+1)).2]
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma edge_affine (x : Slice) (p q : Plane)
    (h : axis₁ p = axis₁ q ∨ axis₂ p = axis₂ q) (a b : ℝ) (hab : a+b = 1) :
    mapSquare x (a • p + b • q) = a • mapSquare x p + b • mapSquare x q := by
  simp only [mapSquare,bilinear,map_add,map_smul,smul_eq_mul]
  rw [show b = 1-a by linarith]
  rcases h with he|he <;> rw [he] <;> module

lemma vertex_mem {R : Body} (hR : Regular 4 R) (i : Fin 4) : vertex 4 i ∈ R.pts := by
  rw [hR.2]
  exact subset_convexHull ℝ _ (mem_range_self i)

lemma edge_image {R : Body} (hR : Regular 4 R) (H : Plane ≃ₜ Plane) {x : Slice}
    (he : EqOn H (mapSquare x) wide) (hx : ∀ i : Fin 4,
      displaced x i = bilinear x (signs i).1 (signs i).2) (i : Fin 4) :
    H '' segment ℝ (vertex 4 i) (vertex 4 (i+1)) =
      segment ℝ (displaced x i) (displaced x (i+1)) := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      H (a • vertex 4 i + b • vertex 4 (i+1)) = a • displaced x i + b • displaced x (i+1) := by
    have hw := reference_subset hR (R.convex (vertex_mem hR i) (vertex_mem hR (i+1)) ha hb hab)
    rw [he hw,edge_affine x _ _ (edge_constant i) _ _ hab,map_vertex hx,map_vertex hx]
  ext p
  constructor
  · rintro ⟨q,⟨a,b,ha,hb,hab,rfl⟩,rfl⟩
    exact ⟨a,b,ha,hb,hab,(h a b ha hb hab).symm⟩
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    exact ⟨_,⟨a,b,ha,hb,hab,rfl⟩,h a b ha hb hab⟩

lemma hull_reference : OrientedHull (vertex 4) := by
  have h := (oriented_hulls (by decide : 3 ≤ 4)).self_of_nhds
  simpa only [show displaced (0:Slice) = vertex 4 from by ext i; simp [displaced]] using h

lemma homeo_image {R : Body} (hn : 3 ≤ 4) (hR : Regular 4 R)
    {x : Slice} (hx : ∀ i : Fin 4, displaced x i = bilinear x (signs i).1 (signs i).2)
    (ho : OrientedHull (displaced x))
    (hb : (body hn hR x).pts = convexHull ℝ (range (displaced x)))
    (H : Plane ≃ₜ Plane) (he : EqOn H (mapSquare x) wide) :
    H '' R.pts = (body hn hR x).pts := by
  have hr : 0 ∈ interior R.pts := by rw [hR.2]; exact center_mem hull_reference
  have hk : 0 ∈ interior (body hn hR x).pts := by rw [hb]; exact center_mem ho
  have h₀ : H 0 = 0 := by
    rw [he (reference_subset hR (interior_subset hr))]
    simp [mapSquare,bilinear]
  apply body_of_frontier H h₀ hr hk
  rw [hR.2,hb,hull_reference.frontier_eq,ho.frontier_eq,image_iUnion]
  exact iUnion_congr (edge_image hR H he hx)

theorem homeo {R : Body} (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∃ H : Plane ≃ₜ Plane,
      LipschitzWith (1+1/2) H ∧ LipschitzWith 2 H.symm ∧ EqOn H (mapSquare x) wide ∧
      H '' R.pts = (body hn hR x).pts := by
  filter_upwards [ambient,Physical.vertices,oriented_hulls hn,body_actual hn hR] with x h hv ho hb
  obtain ⟨H,h₁,h₂,he⟩ := h
  exact ⟨H,h₁,h₂,he,homeo_image hn hR hv ho hb H he⟩

end OrbitFactor.Quad.Physical
end Polygon
