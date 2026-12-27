import Polygon.CapacityPressLimit
import Polygon.CapacityCompress
import Polygon.CapacityDomainFamily

/-! On convex bodies the zero-extension criterion follows by shrinking
about any interior point. Energy compactness and scalar identification
pass to the limit without a boundary trace theorem. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace

attribute [local instance] separable

variable {A R : Body}

theorem supported (hR : R.pts ⊆ A.pts) : Supported A R := by
  intro w hw
  obtain ⟨c,hc⟩ := R.inside
  let a (i : ℕ) := 1 - step (i+1)
  have ha (i : ℕ) : 0 < a i := by
    apply sub_pos.mpr
    unfold step
    rw [div_lt_one (by positivity)]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) i)]
  have ha' (i : ℕ) : a i < 1 := sub_lt_self _ (step_pos _)
  have hl : Tendsto a atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (step_lim.comp (tendsto_add_atTop_nat 1))
  choose v hv hb hd using fun i => compress hR hc (ha i) (ha' i) w hw
  obtain ⟨φ,z,hφ,hz,ht⟩ := compact_subseq (compact A) v hb
  have hm : z ∈ domain A R := by
    rw [← (domain A R).orthogonal_orthogonal,Submodule.mem_orthogonal']
    intro u hu
    exact tendsto_nhds_unique (hz u)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        ((domain A R).inner_right_of_mem_orthogonal (hv (φ i)) hu).symm))
  have hd' (u : functions A) :
      dist (inclusion A z) (inclusion A (trial A u)) ≤
        ‖inclusion A‖ * dist w (trial A u) := by
    obtain ⟨ψ,hψ,hp⟩ := press_limit (interior_mono hR hc) (a := a ∘ φ)
      (fun i => ha (φ i)) (fun i => ha' (φ i)) (hl.comp hφ.tendsto_atTop) u
    apply le_of_tendsto ((ht.comp hψ.tendsto_atTop).dist hp)
    refine Eventually.of_forall fun i => ?_
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm,← map_sub]
    exact ((inclusion A).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hd (φ (ψ i)) u) (inclusion A).opNorm_nonneg)
  obtain ⟨u,hu⟩ := trial_dense w
  have he : dist (inclusion A z) (inclusion A w) ≤ ‖inclusion A‖ * dist w w :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds.dist (((inclusion A).continuous.tendsto _).comp hu))
      (tendsto_const_nhds.mul (tendsto_const_nhds.dist hu)) (Eventually.of_forall fun i => hd' (u i))
  rw [dist_self,mul_zero] at he
  have heq := inclusion_injective A (dist_le_zero.mp he)
  exact (show w ∈ domain A R from heq ▸ hm)

end Polygon.Capacity.Dirichlet
