import Polygon.CapacityBesselPlanarInputs

/-! # Parametrizing an inward path by the positive ground state

The value of a quotient at the boundary gives a one-sided derivative pair
without any smoothness assumption on the parametrization. -/

noncomputable section
namespace Polygon
namespace SideKernel
open Set Filter Topology Capacity

private lemma right_inverse {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) (h₀ : g 0 = 0)
    (hp : ∀ x ∈ Ioc 0 1, 0 < g x) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ Tendsto r (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), r t ∈ Ioc 0 1 ∧ g (r t) = t := by
  have H (t : ℝ) (ht : t ∈ Ioc 0 (g 1)) : ∃ s ∈ Ioc 0 1, g s = t := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hc (show t ∈ Icc (g 0) (g 1) by
      rw [h₀]; exact Ioc_subset_Icc_self ht)
    exact ⟨s,⟨hs.1.lt_of_ne (fun h => ht.1.ne (h₀.symm.trans ((congrArg g h).trans he))),hs.2⟩,he⟩
  choose! z hz he using H
  let r := fun t => if t = 0 then 0 else z t
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), r t ∈ Ioc 0 1 ∧ g (r t) = t := by
    filter_upwards [Ioc_mem_nhdsGT (hp _ (right_mem_Ioc.mpr zero_lt_one))] with t ht
    simp only [r,if_neg ht.1.ne']
    exact ⟨hz t ht,he t ht⟩
  refine ⟨r,by simp [r],tendsto_order.mpr ⟨?_,?_⟩,hr⟩
  · exact fun _ ha => hr.mono fun _ ht => ha.trans ht.1.1
  intro ε hε
  by_cases h : 1 < ε
  · exact hr.mono fun _ ht => ht.1.2.trans_lt h
  have h' := le_of_not_gt h
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h')
    (hc.mono (Icc_subset_Icc_left hε.le))
  have hu' := hp u ⟨hε.trans_le hu.1,hu.2⟩
  filter_upwards [hr,Ioo_mem_nhdsGT hu'] with t ht ht'
  by_contra! hn
  exact ht'.2.not_ge ((hmin (show r t ∈ Icc ε 1 from ⟨hn,ht.1.2⟩)).trans_eq ht.2)

theorem parametrized_value {K : Body} {p : Plane} {f g : Plane → ℝ} {a : ℝ}
    (hp : p ∈ K.pts) (hf : f p = 0) (hg : g p = 0) (hc : ContinuousOn g K.pts)
    (hpos : ∀ x ∈ interior K.pts, 0 < g x)
    (ht : Tendsto (fun x => f x / g x) (𝓝[interior K.pts] p) (𝓝 a)) :
    Dirichlet.PlanarValue K p f g a := by
  obtain ⟨y,hy⟩ := K.inside
  let γ : ℝ → Plane := fun t => t • y + (1-t) • p
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hγ₀ : γ 0 = p := by simp [γ]
  have hγ' (t : ℝ) (ht : t ∈ Ioc 0 1) : γ t ∈ interior K.pts :=
    K.convex.combo_interior_self_mem_interior hy hp ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hγ'' : MapsTo γ (Icc 0 1) K.pts := by
    intro t ht
    exact K.convex (interior_subset hy) hp ht.1 (sub_nonneg.mpr ht.2) (by ring)
  obtain ⟨r,hr₀,hr,hr'⟩ := right_inverse (hc.comp hγ.continuousOn hγ'')
    (show g (γ 0) = 0 by rw [hγ₀,hg]) (fun t h => hpos _ (hγ' _ h))
  let z := γ ∘ r
  have hz : Tendsto z (𝓝[>] 0) (𝓝 p) := by
    simpa only [hγ₀] using hγ.continuousAt.tendsto.comp hr
  have hz' : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior K.pts :=
    hr'.mono fun _ h => hγ' _ h.1
  have hz₀ : z 0 = p := by simp [z,hr₀,hγ₀]
  have hs : (Ioi (0:ℝ)) \ {0} = Ioi 0 := by ext t; simp
  refine Or.inl ⟨z,a,1,hz,hz',one_ne_zero,(div_one a).symm,by rw [hz₀,hf],by rw [hz₀,hg],?_,?_⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope,hs]
    apply (ht.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hz'⟩)).congr'
    filter_upwards [hr'] with t ht'
    change f (z t) / g (z t) = _
    rw [slope_def_field,Function.comp_apply,Function.comp_apply,hz₀,hf,sub_zero,sub_zero,
      show g (z t) = t from ht'.2]
  rw [hasDerivWithinAt_iff_tendsto_slope,hs]
  apply tendsto_const_nhds.congr'
  filter_upwards [hr',self_mem_nhdsWithin] with t ht' (ht₀ : 0 < t)
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,hz₀,hg,sub_zero,sub_zero,
    show g (z t) = t from ht'.2,div_self ht₀.ne']

end SideKernel
end Polygon
