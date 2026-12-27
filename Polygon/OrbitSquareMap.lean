import Polygon.OrbitSquareMapBoundary

/-! # Bijections for the closed square, its interior and boundary -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Square.Domain Filter Topology Set

def box := Icc (-(1/2):ℝ) (1/2) ×ˢ Icc (-(1/2):ℝ) (1/2)

def fromBox : (ℝ × ℝ) ≃ₜ Plane where
  toFun p := frame p.1 p.2
  invFun p := (axis₁ p,axis₂ p)
  left_inv p := by simp only [axis₁_frame,axis₂_frame]
  right_inv p := by simp only [axis₁_apply,axis₂_apply,frame_coords]
  continuous_toFun := continuous_frame continuous_fst continuous_snd
  continuous_invFun := axis₁.continuous_of_finiteDimensional.prodMk
    axis₂.continuous_of_finiteDimensional

lemma box_image {R : Body} (hR : Regular 4 R) : fromBox '' box = R.pts := by
  ext p
  obtain ⟨⟨s,t⟩,rfl⟩ := fromBox.surjective p
  rw [fromBox.injective.mem_set_image]
  change (s,t) ∈ box ↔ frame s t ∈ R.pts
  rw [Square.Domain.mem_iff hR,X_frame,Y_frame]
  simp only [box,mem_prod,mem_Icc]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> constructor <;> constructor <;> linarith

lemma interior_box : interior box = Ioo (-(1/2):ℝ) (1/2) ×ˢ Ioo (-(1/2):ℝ) (1/2) := by
  rw [box,interior_prod_eq,interior_Icc]

def images {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    (T : V → W) (s : Set V) (t : Set W) : Prop :=
  BijOn T s t ∧ BijOn T (interior s) (interior t) ∧ BijOn T (frontier s) (frontier t)

lemma images_of_homeo {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    (H : V ≃ₜ W) {s : Set V} {t : Set W} (h : H '' s = t) : images H s t := by
  subst t
  unfold images
  rw [← H.image_interior,← H.image_frontier]
  exact ⟨H.injective.injOn.bijOn_image,H.injective.injOn.bijOn_image,
    H.injective.injOn.bijOn_image⟩

theorem map_images {R : Body} (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), images (mapSquare x) R.pts (body hn hR x).pts := by
  filter_upwards [homeo hn hR] with x hx
  obtain ⟨H,_,_,he,hi⟩ := hx
  obtain ⟨h₁,h₂,h₃⟩ := images_of_homeo H hi
  have h := he.mono (reference_subset hR)
  have hf : frontier R.pts ⊆ R.pts := frontier_subset_closure.trans_eq R.compact.isClosed.closure_eq
  exact ⟨h₁.congr h,h₂.congr (h.mono interior_subset),h₃.congr (h.mono hf)⟩

theorem bilinear_images {R : Body} (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice),
      images (fun t : ℝ × ℝ => bilinear x t.1 t.2) box (body hn hR x).pts := by
  filter_upwards [map_images hn hR] with x hx
  obtain ⟨h₁,h₂,h₃⟩ := hx
  obtain ⟨b₁,b₂,b₃⟩ := images_of_homeo fromBox (box_image hR)
  have he : mapSquare x ∘ fromBox = fun t : ℝ × ℝ => bilinear x t.1 t.2 :=
    funext fun t => mapSquare_frame x t.1 t.2
  rw [← he]
  exact ⟨h₁.comp b₁,h₂.comp b₂,h₃.comp b₃⟩

end OrbitFactor.Quad.Physical
end Polygon
