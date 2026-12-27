import Polygon.OrbitWordParamConeJetCompact

/-! # Bounds for affine sections of spatial symbols -/


noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}


lemma affine_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane →L[ℝ] E) (hL : ‖L‖ ≤ 1) (u : E)
    {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f (u+L x)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun v => f (u+L v)) x‖ ≤ ‖iteratedFDeriv ℝ j f (u+L x)‖ := by
  let g := fun v => f (u+v)
  have hg : ContDiffAt ℝ j g (L x) :=
    (contDiffAt_infty.mp hf j).comp _ (f:=fun v => u+v) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨s,hs,hg'⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,ho,hx⟩ := _root_.mem_nhds_iff.mp hs
  have ho' := ho.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hg'.mono ht) ho.uniqueDiffOn
    ho'.uniqueDiffOn hx (i:=j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ho' (show x ∈ L ⁻¹' t from hx),
    iteratedFDerivWithin_of_isOpen _ ho hx] at he
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ _
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  unfold g
  rw [iteratedFDeriv_comp_add_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

omit [NeZero N] in
lemma sections_jet {f : SceneDomain N → ℂ} (hf : ContDiffAt ℝ ∞ f (z,x,y)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun v => f (z,v,y)) x‖ ≤ ‖iteratedFDeriv ℝ j f (z,x,y)‖ ∧
    ‖iteratedFDeriv ℝ j (fun v => f (z,x,v)) y‖ ≤ ‖iteratedFDeriv ℝ j f (z,x,y)‖ := by
  let L : Plane →L[ℝ] SceneDomain N :=
    (0 : Plane →L[ℝ] space N).prod ((ContinuousLinearMap.id ℝ Plane).prod (0 : Plane →L[ℝ] Plane))
  let R : Plane →L[ℝ] SceneDomain N :=
    (0 : Plane →L[ℝ] space N).prod ((0 : Plane →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ Plane))
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one <| by
    intro v
    simp [L,Prod.norm_def]
  have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one <| by
    intro v
    simp [R,Prod.norm_def]
  have h₁ (v : Plane) : (z,0,y)+L v = (z,v,y) := by simp [L,Prod.mk_add_mk]
  have h₂ (v : Plane) : (z,x,0)+R v = (z,x,v) := by simp [R,Prod.mk_add_mk]
  constructor
  · simpa only [h₁] using affine_jet (x:=x) (f:=f) L hL (z,0,y) (by rwa [h₁]) j
  simpa only [h₂] using affine_jet (x:=y) (f:=f) R hR (z,x,0) (by rwa [h₂]) j

end Polygon.Transfer.NormalForm.Sectors
