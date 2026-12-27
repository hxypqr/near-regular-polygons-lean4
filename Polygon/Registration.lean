import Polygon.Selection

/-! Optimal registration in the definition of the distance modulo rigid motions. -/
noncomputable section
namespace Polygon
open Filter Topology Metric Set

namespace Registration

def linear (e : Plane ≃ᵢ Plane) : Plane →L[ℝ] Plane :=
  e.toRealLinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap

lemma decompose (e : Plane ≃ᵢ Plane) (x : Plane) : e x = linear e x + e 0 := by
  change e x = e.toRealLinearIsometryEquiv x + e 0
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_add_cancel]

lemma norm_one (e : Plane ≃ᵢ Plane) : ‖linear e‖ = 1 :=
  e.toRealLinearIsometryEquiv.norm_toContinuousLinearMap

lemma limit_map {e : ℕ → Plane ≃ᵢ Plane} {A : Plane →L[ℝ] Plane}
    (h : Tendsto (fun i => linear (e i)) atTop (𝓝 A)) (b : Plane) :
    ∃ f : Plane ≃ᵢ Plane, ∀ x, f x = A x + b := by
  have hA (x : Plane) : ‖A x‖ = ‖x‖ := by
    have hc : Continuous (fun L : Plane →L[ℝ] Plane => ‖L x‖) := by fun_prop
    have ht : Tendsto (fun i => ‖linear (e i) x‖) atTop (𝓝 ‖A x‖) :=
      (hc.tendsto A).comp h
    refine tendsto_nhds_unique ht ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      ((e i).toRealLinearIsometryEquiv.norm_map x).symm)
  let B : Plane →ₗᵢ[ℝ] Plane := ⟨A.toLinearMap,hA⟩
  let F := LinearIsometryEquiv.ofSurjective B
    (LinearMap.surjective_of_injective (f := B.toLinearMap) B.injective)
  exact ⟨F.toIsometryEquiv.trans (IsometryEquiv.addRight b),fun _ => rfl⟩

lemma estimate (K : Body) (e f : Plane ≃ᵢ Plane) (A : Plane →L[ℝ] Plane) (b : Plane)
    (hf : ∀ x, f x = A x + b) (M : ℝ) (hm : 0 ≤ M) (hx : ∀ x ∈ K.pts, ‖x‖ ≤ M) :
    hausdorffDist (f '' K.pts) (e '' K.pts) ≤ dist (linear e) A * M + dist (e 0) b := by
  have h (x : Plane) (hK : x ∈ K.pts) :
      dist (e x) (f x) ≤ dist (linear e) A * M + dist (e 0) b := by
    rw [decompose e x, hf]
    apply (dist_add_add_le _ _ _ _).trans
    apply add_le_add_left
    rw [dist_eq_norm,dist_eq_norm]
    exact ((linear e - A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (hx x hK) (norm_nonneg _))
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx',rfl⟩
    exact ⟨_,⟨x,hx',rfl⟩,(dist_comm _ _).trans_le (h x hx')⟩
  · rintro _ ⟨x,hx',rfl⟩
    exact ⟨_,⟨x,hx',rfl⟩,h x hx'⟩
end Registration

open Registration

theorem gap_attained (K R : Body) :
    ∃ f : Plane ≃ᵢ Plane, hausdorffDist (f '' K.pts) R.pts = gap K R := by
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨M,hM⟩ := K.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨N,hN⟩ := R.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hm := (norm_nonneg x).trans (hM x hx)
  have h (i : ℕ) : ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' K.pts) R.pts < gap K R + step i :=
    exists_lt_of_ciInf_lt (show gap K R < gap K R + step i from lt_add_of_pos_right _ (step_pos i))
  choose e he using h
  have hb (i : ℕ) : e i 0 ∈ closedBall (0 : Plane) (‖x‖ + (gap K R + 1) + N) := by
    obtain ⟨y,hy,hy'⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem (e i) hx) (he i)
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (K.nonempty.image (e i)) R.nonempty
        (K.compact.image (e i).continuous).isBounded R.compact.isBounded)
    have hs : step i ≤ 1 := by
      rw [step,div_le_iff₀ (by positivity)]
      simp
    apply mem_closedBall.mpr
    have h₁ := dist_triangle (e i 0) (e i x) y
    rw [(e i).dist_eq,dist_zero_left] at h₁
    have h₂ := dist_triangle (e i 0) y 0
    rw [dist_zero_right y] at h₂
    have h₃ : ‖y‖ ≤ N := hN y hy
    linarith
  obtain ⟨b,_,φ,hφ,hb'⟩ := (isCompact_closedBall _ _).tendsto_subseq (x := fun i => e i 0) hb
  have hc (i : ℕ) : linear (e (φ i)) ∈ closedBall (0 : Plane →L[ℝ] Plane) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_one]
  obtain ⟨A,_,ψ,hψ,hA⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := fun i => linear (e (φ i))) hc
  let σ := φ ∘ ψ
  obtain ⟨f,hf⟩ := limit_map (e := e ∘ σ) hA b
  refine ⟨f,le_antisymm ?_ (gap_le _ _ _)⟩
  have ht : Tendsto (fun i => dist (linear (e (σ i))) A * M + dist (e (σ i) 0) b +
      (gap K R + step (σ i))) atTop (𝓝 (gap K R)) := by
    have h₁ := tendsto_iff_dist_tendsto_zero.mp hA
    have h₂ := tendsto_iff_dist_tendsto_zero.mp (hb'.comp hψ.tendsto_atTop)
    have h₃ := step_lim.comp (hφ.comp hψ).tendsto_atTop
    simpa only [σ,Function.comp_def,zero_mul,zero_add,add_zero] using
      (((h₁.mul_const M).add h₂).add (h₃.const_add (gap K R)))
  apply ge_of_tendsto ht
  filter_upwards with i
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (K.nonempty.image f)
    (K.nonempty.image (e (σ i))) (K.compact.image f.continuous).isBounded
    (K.compact.image (e (σ i)).continuous).isBounded
  exact (hausdorffDist_triangle fin).trans
    (add_le_add (estimate K _ f A b hf M hm hM) (he _).le)

theorem gap_zero_iff {K R : Body} : gap K R = 0 ↔ Congruent K R := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := gap_attained K R
    exact congruent_of_fit (hf.trans h).le
  · rintro ⟨f,hf⟩
    apply le_antisymm _ (gap_nonneg _ _)
    exact (gap_le K R f).trans (by
      rw [hf]
      exact hausdorffDist_le_of_mem_dist le_rfl (fun x hx => ⟨x,hx,(dist_self _).le⟩)
        (fun x hx => ⟨x,hx,(dist_self _).le⟩))

end Polygon
