import Polygon.CapacityHelmHalf

/-! # The local half-plane of a planar convex body at a non-extreme point -/

noncomputable section
namespace Polygon
namespace Strict.Helm
open Set MeasureTheory Real Filter Topology Metric Tangential Contact
open scoped RealInnerProductSpace

variable {K : Body} {x : Plane}

private lemma wall_segment {θ : ℝ} (hx : x ∈ K.pts) (hn : x ∉ K.pts.extremePoints ℝ)
    (hs : ∀ p ∈ K.pts, face θ p ≤ face θ x) :
    ∀ᶠ p in 𝓝 x, face θ p = face θ x → p ∈ K.pts := by
  have hex : ∃ a ∈ K.pts, ∃ b ∈ K.pts, x ∈ openSegment ℝ a b ∧ a ≠ x := by
    by_contra! h
    exact hn ⟨hx,fun _ ha _ hb h' => h _ ha _ hb h'⟩
  obtain ⟨a,ha,b,hb,⟨l,m,hl,hm,ht,he⟩,hne⟩ := hex
  have ha' : face θ a = face θ x := by
    have h := congrArg (face θ) he
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    apply le_antisymm (hs a ha)
    nlinarith [mul_le_mul_of_nonneg_left (hs b hb) hm.le,congrArg (· * face θ x) ht]
  have hb' : face θ b = face θ x := by
    have h := congrArg (face θ) he
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ha'] at h
    apply mul_left_cancel₀ hm.ne'
    nlinarith [congrArg (· * face θ x) ht]
  let A := face (θ+π/2)
  have hd : A a - A b ≠ 0 := by
    intro hz
    have h : a = b := pair_injective (s:=θ) (t:=θ+π/2) (by simp)
      (ha'.trans hb'.symm) (sub_eq_zero.mp hz)
    rw [← h,← add_smul,ht,one_smul] at he
    exact hne he
  let α (p : Plane) := (A p - A b) / (A a - A b)
  have hc : Continuous α := (A.continuous_of_finiteDimensional.sub continuous_const).div_const _
  have hα : α x = l := by
    have h := congrArg A he
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    apply (div_eq_iff hd).mpr
    nlinarith [congrArg (· * A b) ht]
  have hα' : α x ∈ Ioo (0:ℝ) 1 := by rw [hα]; exact ⟨hl,by linarith⟩
  filter_upwards [(hc.tendsto x).eventually (isOpen_Ioo.mem_nhds hα')] with p hp h
  have he' : α p • a + (1-α p) • b = p := by
    apply pair_injective (s:=θ) (t:=θ+π/2) (by simp)
    · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ha',hb',h]
      ring
    change A _ = A p
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hu : α p * (A a - A b) = A p - A b := div_mul_cancel₀ _ hd
    linarith
  exact he' ▸ K.convex ha hb hp.1.le (sub_nonneg.mpr hp.2.le) (by ring)

lemma local_half_plane (hx : x ∈ K.pts) (hn : x ∉ K.pts.extremePoints ℝ)
    (ho : x ∉ interior K.pts) :
    ∃ v : Plane, ‖v‖ = 1 ∧ (∀ p ∈ K.pts, ⟪v,p⟫ ≤ ⟪v,x⟫) ∧
      ∀ᶠ p in 𝓝 x, ⟪v,p⟫ ≤ ⟪v,x⟫ → p ∈ K.pts := by
  obtain ⟨v,hv,hs⟩ := supporting ho
  refine ⟨v,hv,hs,?_⟩
  have hline : ∀ᶠ p in 𝓝 x, ⟪v,p⟫ = ⟪v,x⟫ → p ∈ K.pts := by
    obtain ⟨θ,rfl⟩ := CornerRate.Kernel.unit_direction hv
    simp_rw [ray_inner] at hs ⊢
    exact wall_segment hx hn hs
  obtain ⟨z,hz⟩ := K.inside
  have hd : 0 < ⟪v,x⟫ - ⟪v,z⟫ := by
    have hsur : Function.Surjective (dot v) := by
      intro r
      refine ⟨r • v,?_⟩
      rw [dot_eval,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    have hh := ((dot v).isOpenMap_of_finiteDimensional hsur).mapsTo_interior
      (show MapsTo (dot v) K.pts (Iic ⟪v,x⟫) from fun _ h => hs _ h) hz
    rw [interior_Iic] at hh
    exact sub_pos.mpr hh
  let τ (p : Plane) := (⟪v,x⟫-⟪v,p⟫)/(⟪v,x⟫-⟪v,z⟫)
  let w (p : Plane) := (1-τ p)⁻¹ • (p-τ p • z)
  have ht : Tendsto τ (𝓝 x) (𝓝 0) := by
    simpa [τ] using (show Continuous τ by unfold τ; fun_prop).tendsto x
  have hw : Tendsto w (𝓝 x) (𝓝 x) := by
    have h := ((ht.const_sub 1).inv₀ (by norm_num)).smul
      ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).sub (ht.smul_const z))
    simpa [w] using h
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),hw.eventually hline] with p hp hb hy
  have h₁ : 0 < 1-τ p := sub_pos.mpr hp
  have h₂ : 0 ≤ τ p := div_nonneg (sub_nonneg.mpr hy) hd.le
  have he : (1-τ p) • w p + τ p • z = p := by
    unfold w
    rw [smul_inv_smul₀ h₁.ne',sub_add_cancel]
  have hf : ⟪v,w p⟫ = ⟪v,x⟫ := by
    have h := congrArg (fun a => ⟪v,a⟫) he
    simp only [inner_add_right,real_inner_smul_right] at h
    have hτ : τ p * (⟪v,x⟫-⟪v,z⟫) = ⟪v,x⟫-⟪v,p⟫ := div_mul_cancel₀ _ hd.ne'
    apply mul_left_cancel₀ h₁.ne'
    linarith
  exact he ▸ K.convex (hb hf) (interior_subset hz) h₁.le h₂ (sub_add_cancel _ _)

end Strict.Helm
end Polygon
