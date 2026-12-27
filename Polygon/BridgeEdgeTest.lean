import Polygon.BridgeEdgeMask

/-! # Uniform smooth cutoff bounds and continuous dependence on the moving frames -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Set Filter Topology Metric Real
open scoped ContDiff RealInnerProductSpace

variable {χ : ℝ → ℝ} {A : Body} {c v : ℕ → Plane} {c₀ v₀ : Plane}

private lemma smooth_param_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Plane → ℝ) (h : ContDiff ℝ ∞ (Function.uncurry H)) :
    Continuous (fun z : E × Plane => Strict.grad (H z.1) z.2) := by
  let G : (E × Plane) → Plane → ℝ := fun z => H z.1
  have ha : ContDiff ℝ ∞ (fun z : (E × Plane) × Plane => (z.1.1,z.2)) := by fun_prop
  have hd : ContDiff ℝ ∞ (Function.uncurry G) := h.comp ha
  have hf : ContDiff ℝ 0 (fun z => fderiv ℝ (G z) z.2) :=
    hd.fderiv contDiff_snd (by norm_num)
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp hf.continuous

lemma mask_grad_cont (hc : ContDiff ℝ ∞ χ) (B : ContDiffBump (0:ℝ)) :
    Continuous (fun z : (Plane × Plane) × Plane => Strict.grad (mask χ B z.1.1 z.1.2) z.2) :=
  smooth_param_grad (E:=Plane × Plane) (fun z => mask χ B z.1 z.2) ((test_smooth hc B).pow 2)

set_option maxHeartbeats 500000 in
lemma mask_bounded (hc : ContDiff ℝ ∞ χ) (B : ContDiffBump (0:ℝ))
    (A : Body) (ht : Tendsto c atTop (𝓝 c₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    ∃ D : ℝ, ∀ᶠ k in atTop, ∀ p ∈ A.pts, |mask χ B (c k) (v k) p| ≤ D ∧
      ‖Strict.grad (mask χ B (c k) (v k)) p‖ ≤ D := by
  have hg := mask_grad_cont hc B
  have hk := (isCompact_closedBall (c₀,v₀) 1).prod A.compact
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn ((test_smooth hc B).pow 2).continuous.continuousOn
  obtain ⟨D',hD'⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max D D',?_⟩
  filter_upwards [(ht.prodMk_nhds hv).eventually (closedBall_mem_nhds _ zero_lt_one)] with k hk' p hp
  rw [← Real.norm_eq_abs]
  exact ⟨(hD ((c k,v k),p) ⟨hk',hp⟩).trans (le_max_left ..),
    (hD' ((c k,v k),p) ⟨hk',hp⟩).trans (le_max_right ..)⟩

def testMap (A : Body) (hc : ContDiff ℝ ∞ χ) (B : ContDiffBump (0:ℝ)) :
    C(Plane × Plane,C(A.pts,ℝ)) :=
  (show C((Plane × Plane) × A.pts,ℝ) from by
    have ht : Continuous (fun z : (Plane × Plane) × A.pts => (z.1,z.2.val)) := by fun_prop
    exact ⟨_,(test_smooth hc B).continuous.comp ht⟩).curry

lemma test_apply [CompactSpace A.pts] (hc : ContDiff ℝ ∞ χ) (B : ContDiffBump (0:ℝ))
    (c v p : Plane) (hp : p ∈ A.pts) :
    testMap A hc B (c,v) ((model A).e p) = test χ B c v p := by
  rw [show (model A).e p = ⟨p,hp⟩ from (model A).fixed ⟨p,hp⟩]
  rfl

end SideKernel.Edge
end Polygon
