import Polygon.CapacityHelmFamily

/-! # Simultaneous strong mass compactness on varying domains -/
noncomputable section
namespace Polygon.Capacity.Dirichlet.Family
open Filter Set Metric
open scoped Topology RealInnerProductSpace
attribute [local instance] Dirichlet.separable
variable {A R : Body} {P K : ℕ → Body} (F : Family A R P K)

lemma outer_energy (i j : ℕ) :
    ‖(F.spaces.pair i).outerMode j‖ ^ 2 = eigen (P i) j := by
  have h := F.weakMode_weak i j _ (F.weakMode_mem i j)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq, F.weakMode_norm,one_pow,mul_one] at h
  exact h

lemma outer_bound (h : Approaches P R) (j : ℕ) :
    ∃ C : ℝ, ∀ i, ‖(F.spaces.pair i).outerMode j‖ ≤ C := by
  obtain ⟨D,hD⟩ := (Selection.spectral_continuity scaled_inclusion h j).bddAbove_range
  refine ⟨Real.sqrt D,fun i => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [F.outer_energy]
  exact hD (mem_range_self i)

theorem mass_subsequence (h : Approaches P R) :
    ∃ (ψ : ℕ → ℕ) (v : ℕ → Strict.Scalar), StrictMono ψ ∧
    ∀ j, Tendsto (fun i => (F.weakMode (ψ i) j).1) atTop (𝓝 (v j)) := by
  choose C hC using F.outer_bound h
  let U (j : ℕ) := closure (inclusion A '' closedBall 0 (C j))
  have hc : IsCompact (Set.pi univ U) :=
    isCompact_univ_pi fun j => (compact A).isCompact_closure_image_closedBall (C j)
  let u (i j : ℕ) := (F.weakMode i j).1
  have hm (i : ℕ) : u i ∈ Set.pi univ U := by
    intro j _
    exact subset_closure ⟨(F.spaces.pair i).outerMode j,
      by rw [mem_closedBall,dist_zero_right]; exact hC j i,rfl⟩
  obtain ⟨v,_,ψ,hψ,hv⟩ := hc.tendsto_subseq hm
  exact ⟨ψ,v,hψ,tendsto_pi_nhds.mp hv⟩

end Polygon.Capacity.Dirichlet.Family
