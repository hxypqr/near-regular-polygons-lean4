import Polygon.DomainPacking
import Polygon.Strip

/-! Two compactly supported trials in a convex body. Homotheties
centred at the endpoints of a segment move one slab into two disjoint
slabs. The common Rayleigh bound controls the second eigenvalue. -/

noncomputable section
namespace Polygon.Trials
open Set MeasureTheory

set_option maxHeartbeats 900000 in
/-- Two disjoint, nonzero trial functions suffice for the second min-max bound. -/
theorem pair_bound (K : Body) {u v : Plane → ℝ} {b : ℝ}
    (hu : Smooth u) (hv : Smooth v) (hu' : tsupport u ⊆ interior K.pts)
    (hv' : tsupport v ⊆ interior K.pts)
    (hd : Disjoint (tsupport u) (tsupport v))
    (hm : 0 < mass u) (hn : 0 < mass v)
    (huE : energy u ≤ b * mass u) (hvE : energy v ≤ b * mass v) :
    eigen K 1 ≤ b := by
  have hu0 : u ≠ 0 := by intro e; simp [e,mass] at hm
  have hv0 : v ≠ 0 := by intro e; simp [e,mass] at hn
  have hdis : Disjoint (ℝ ∙ u) (ℝ ∙ v) := by
    apply Submodule.disjoint_span_singleton.mpr
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hv0
    have hpv : p ∈ tsupport v := subset_tsupport _ hp
    have hpu : p ∈ tsupport u := by
      rw [← hc] at hpv
      exact tsupport_smul_subset_right (fun _ => c) u hpv
    exact False.elim (Set.disjoint_left.mp hd hpu hpv)
  apply csInf_le (show BddBelow {c | admissible K 1 c} from ⟨0,fun _ h => admissible_nonneg h⟩)
  refine ⟨(ℝ ∙ u) ⊔ (ℝ ∙ v),by infer_instance,?_,?_⟩
  · have h := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u) (ℝ ∙ v)
    rw [hdis.eq_bot,finrank_span_singleton hu0,finrank_span_singleton hv0] at h
    simpa using h
  intro w hw
  obtain ⟨f,hf,g,hg,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hg
  have hs : tsupport (c • u) ⊆ tsupport u := tsupport_smul_subset_right (fun _ => c) u
  have ht : tsupport (d • v) ⊆ tsupport v := tsupport_smul_subset_right (fun _ => d) v
  have hc := hu.scale c
  have he := hv.scale d
  refine ⟨hc.cd.add he.cd,hc.cp.add he.cp,?_,?_⟩
  · exact (tsupport_add _ _).trans (union_subset (hs.trans hu') (ht.trans hv'))
  obtain ⟨hM,hE⟩ := add_disjoint hc he (hd.mono hs ht)
  change energy (c • u + d • v) ≤ b * mass (c • u + d • v)
  rw [hM,hE,energy_scale c hu,energy_scale d hv,mass_scale,mass_scale,mul_add,
    mul_left_comm b (c^2),mul_left_comm b (d^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left huE (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hvE (sq_nonneg _))

/-- A trial in a slab of length `l` packs twice after contraction by
`1-s`, provided the two centres are separated by `(1-s) * l / s`. -/
theorem two_copies (K : Body) (x y : Plane) (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (v : Plane) (hv : ‖v‖ = 1) (he : height x v y = dist x y)
    {s l a b : ℝ} (hs : 0 < s) (hs' : s < 1) (hl : (1-s)*l = s*dist x y)
    {u : Plane → ℝ} (hu : Smooth u) (hin : tsupport u ⊆ interior K.pts)
    (hslab : ∀ p ∈ tsupport u, height x v p ∈ Set.Ioo a (a+l))
    (hm : 0 < mass u) (hb : energy u ≤ b * mass u) :
    eigen K 1 ≤ b/(1-s)^2 := by
  -- The unit direction fixes the length convention. Only its endpoint height enters below.
  have _ := hv
  have hq := sub_pos.mpr hs'
  let e := IsometryEquiv.refl Plane
  let φ := fun z => Scaling.similarity e z hq
  let f := fun z => u ∘ (φ z).symm
  have smooth (z) : Smooth (f z) := Scaling.smooth_transport e z hq hu
  have supported (z : Plane) (hz : z ∈ K.pts) : tsupport (f z) ⊆ interior K.pts := by
    refine Scaling.transport_support (P:=K) e z hq ?_ hin
    intro p hp
    change z + (1-s) • (p-z) ∈ K.pts
    rw [show z + (1-s) • (p-z) = s • z + (1-s) • p by module]
    exact K.convex hz hp hs.le hq.le (by ring)
  have pos (z : Plane) : 0 < mass (f z) := by
    change 0 < mass (u ∘ (Scaling.similarity e z hq).symm)
    rw [Scaling.mass_transport]
    positivity
  have ray (z : Plane) : energy (f z) ≤ b/(1-s)^2 * mass (f z) := by
    refine (Scaling.energy_transport e z hq hu).trans (hb.trans_eq ?_)
    change b * mass u = b/(1-s)^2 * mass (u ∘ (Scaling.similarity e z hq).symm)
    rw [Scaling.mass_transport,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine pair_bound K (smooth x) (smooth y) (supported x hx) (supported y hy)
    ?_ (pos x) (pos y) (ray x) (ray y)
  have hh (z p : Plane) : height x v (φ z p) = s * height x v z + (1-s) * height x v p := by
    unfold height
    rw [show φ z p - x = s • (z-x) + (1-s) • (p-x) by
          change z + (1-s) • (p-z) - x = _
          module,
        inner_add_right,real_inner_smul_right,real_inner_smul_right]
  apply Set.disjoint_left.mpr
  intro p h₁ h₂
  have hx' := (hslab ((φ x).symm p) (tsupport_comp_subset_preimage u (φ x).symm.continuous h₁)).2
  have hy' := (hslab ((φ y).symm p) (tsupport_comp_subset_preimage u (φ y).symm.continuous h₂)).1
  have ex := hh x ((φ x).symm p)
  have ey := hh y ((φ y).symm p)
  rw [(φ x).apply_symm_apply,show height x v x = 0 by simp [height],mul_zero] at ex
  rw [(φ y).apply_symm_apply,he] at ey
  linarith only [mul_lt_mul_of_pos_left hx' hq,mul_lt_mul_of_pos_left hy' hq,ex,ey,hl]

end Polygon.Trials
