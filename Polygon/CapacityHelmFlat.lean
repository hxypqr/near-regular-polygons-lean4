import Polygon.BridgeGroundLocalWall

/-! A supporting line remains in the convex body until it meets
an extreme point. The argument uses connectedness of a flat interval. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace

variable {K : Body} {x v : Plane}

lemma support_strict (hv : ‖v‖ = 1) (hs : ∀ p ∈ K.pts, ⟪v,p⟫ ≤ ⟪v,x⟫)
    {p : Plane} (hp : p ∈ interior K.pts) : ⟪v,p⟫ < ⟪v,x⟫ := by
  have hsur : Function.Surjective (Contact.dot v) := by
    intro a
    refine ⟨a • v,?_⟩
    rw [Contact.dot_eval,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  have he := ((Contact.dot v).isOpenMap_of_finiteDimensional hsur).mapsTo_interior
    (show MapsTo (Contact.dot v) K.pts (Iic ⟪v,x⟫) from fun _ h => hs _ h) hp
  rw [interior_Iic] at he
  exact he

lemma open_wall (hv : ‖v‖ = 1) (hs : ∀ p ∈ K.pts, ⟪v,p⟫ ≤ ⟪v,x⟫)
    {y : Plane} (hy : y ∈ K.pts) (hn : y ∉ K.pts.extremePoints ℝ)
    (he : ⟪v,y⟫ = ⟪v,x⟫) :
    y ∈ interior {p | ⟪v,p⟫ = ⟪v,x⟫ → p ∈ K.pts} := by
  have ho : y ∉ interior K.pts := fun h => (support_strict hv hs h).ne he
  obtain ⟨w,_,_,ht⟩ := local_half_plane hy hn ho
  let U := interior {p | ⟪w,p⟫ ≤ ⟪w,y⟫ → p ∈ K.pts}
  have hu : U ∈ 𝓝 y := interior_mem_nhds.mpr ht
  have hr : Tendsto (fun p => y + (y-p)) (𝓝 y) (𝓝 y) := by
    simpa using (show Continuous (fun p => y + (y-p)) by fun_prop).tendsto y
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [ht,hr hu] with p hp hp' h
  apply hp
  by_contra! hl
  have hw : ⟪w,y + (y-p)⟫ < ⟪w,y⟫ := by rw [inner_add_right,inner_sub_right];linarith
  have hi : y + (y-p) ∈ interior K.pts := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [isOpen_interior.mem_nhds hp',
      (isOpen_lt (show Continuous (fun q : Plane => ⟪w,q⟫) by fun_prop)
        continuous_const).mem_nhds hw] with q hq ht'
    exact (show ⟪w,q⟫ ≤ ⟪w,y⟫ → q ∈ K.pts from interior_subset hq) ht'.le
  have h' := support_strict hv hs hi
  rw [inner_add_right,inner_sub_right,he,h] at h'
  linarith

theorem wall_interval {r : ℝ} (hr : 0 < r) (hx : x ∈ K.pts) (hv : ‖v‖ = 1)
    (hs : ∀ p ∈ K.pts, ⟪v,p⟫ ≤ ⟪v,x⟫)
    (ha : ∀ z ∈ K.pts.extremePoints ℝ, r ≤ dist x z)
    {y : Plane} (hy : dist y x < r) (he : ⟪v,y⟫ = ⟪v,x⟫) : y ∈ K.pts := by
  let S := ball x r ∩ {p | ⟪v,p⟫ = ⟪v,x⟫}
  let U := interior {p | ⟪v,p⟫ = ⟪v,x⟫ → p ∈ K.pts}
  have hc : Convex ℝ S := by
    refine (convex_ball x r).inter ?_
    intro p hp q hq a b _ _ hab
    change ⟪v,p⟫ = ⟪v,x⟫ at hp
    change ⟪v,q⟫ = ⟪v,x⟫ at hq
    change ⟪v,a • p + b • q⟫ = ⟪v,x⟫
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hp,hq,← add_mul,hab,one_mul]
  have h (p : Plane) (hp : p ∈ S) (hk : p ∈ K.pts) : p ∈ U :=
    open_wall hv hs hk (fun hn => (ha p hn).not_gt (dist_comm x p ▸ mem_ball.mp hp.1)) hp.2
  have hsub : S ⊆ U ∪ K.ptsᶜ := fun p hp => or_iff_not_imp_right.mpr fun h' =>
    h p hp (by simpa using h')
  have hx' : x ∈ S := ⟨mem_ball_self hr,rfl⟩
  by_contra h'
  obtain ⟨q,hq,hq',hq''⟩ := hc.isPreconnected U K.ptsᶜ isOpen_interior
    K.compact.isClosed.isOpen_compl hsub ⟨x,hx',h x hx' hx⟩ ⟨y,⟨hy,he⟩,h'⟩
  exact hq'' ((show ⟪v,q⟫ = ⟪v,x⟫ → q ∈ K.pts from interior_subset hq') hq.2)

end Polygon.Strict.Helm
