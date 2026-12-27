import Polygon.CornerRateKernelBrownian

/-! # Boundary contacts for translated and pinned paths

The feasible set of initial points (or endpoint pairs) is convex, so
almost none of its points lie on its frontier. Translating both endpoints
by the same amount translates every interpolated point by that amount.
This argument even works for arbitrary families of displacements. -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open Set MeasureTheory Filter Topology

theorem translates_any (K : Body) {ι : Type} (u : ι → Plane) :
    ∀ᵐ x ∂(volume : Measure Plane), (∀ i, x + u i ∈ K.pts) →
      ∀ i, x + u i ∈ interior K.pts := by
  let S := Erosion.erode K.pts 1 (range u)
  have hf : ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier S := by
    rw [ae_iff]
    simpa [S] using (Erosion.convex K 1 (range u)).addHaar_frontier volume
  filter_upwards [hf] with x hx h i
  have hm : x ∈ S := by
    rintro _ ⟨j,rfl⟩
    simpa using h j
  have hi : x ∈ interior S := by
    by_contra hn
    exact hx ⟨subset_closure hm,hn⟩
  refine (isOpenMap_add_right (u i)).mapsTo_interior
    (show MapsTo (fun z => z + u i) S K.pts from ?_) hi
  intro z hz
  simpa using hz (u i) (mem_range_self i)

theorem translates (K : Body) {ι : Type} [TopologicalSpace ι] [CompactSpace ι]
    (u : ι → Plane) (hu : Continuous u) :
    ∀ᵐ x ∂(volume : Measure Plane), (∀ i, x + u i ∈ K.pts) →
      ∀ i, x + u i ∈ interior K.pts := by
  have _ := hu
  exact translates_any K u

theorem segments_any (K : Body) {ι : Type} (t : ι → ℝ) (u : ι → Plane) :
    ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      (∀ i, z.1 + t i • (z.2 - z.1) + u i ∈ K.pts) →
        ∀ i, z.1 + t i • (z.2 - z.1) + u i ∈ interior K.pts := by
  let F (z : Plane × Plane) (i : ι) := z.1 + t i • (z.2 - z.1) + u i
  let S := {z : Plane × Plane | ∀ i, F z i ∈ K.pts}
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab i
    have he : F (a • x + b • y) i = a • F x i + b • F y i := by
      simp only [F,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
      have hh : a • u i + b • u i = u i := Convex.combo_self hab (u i)
      linear_combination (norm := module) -hh
    rw [he]
    exact K.convex (hx i) (hy i) ha hb hab
  have hf : ∀ᵐ z ∂(volume : Measure (Plane × Plane)), z ∉ frontier S := by
    rw [Measure.volume_eq_prod]
    simp only [ae_iff,not_not,setOf_mem_eq]
    exact hc.addHaar_frontier (volume.prod volume)
  filter_upwards [hf] with z hz h i
  have hi : z ∈ interior S := by
    by_contra hn
    exact hz ⟨subset_closure (show z ∈ S from h),hn⟩
  let G (y : Plane) := (z.1 + (y - F z i), z.2 + (y - F z i))
  have hG : Continuous G := by unfold G; fun_prop
  have ht : Tendsto G (𝓝 (F z i)) (𝓝 z) := by
    simpa [G] using hG.tendsto (F z i)
  apply mem_interior_iff_mem_nhds.mpr
  have hm : G ⁻¹' S ∈ 𝓝 (F z i) := ht (mem_interior_iff_mem_nhds.mp hi)
  apply mem_of_superset hm
  intro y hy
  have he : F (G y) i = y := by
    change z.1 + (y - F z i) + t i •
      (z.2 + (y - F z i) - (z.1 + (y - F z i))) + u i = y
    rw [add_sub_add_right_eq_sub]
    unfold F
    abel
  exact he ▸ (show F (G y) i ∈ K.pts from hy i)

theorem segments (K : Body) (u : Motion.Time → Plane) (hu : Continuous u) :
    ∀ᵐ z ∂(volume : Measure (Plane × Plane)),
      (∀ i : Motion.Time, z.1 + i.val • (z.2 - z.1) + u i ∈ K.pts) →
        ∀ i : Motion.Time, z.1 + i.val • (z.2 - z.1) + u i ∈ interior K.pts := by
  have _ := hu
  exact segments_any K (fun i : Motion.Time => i.val) u

end CornerRate.Kernel
end Polygon
