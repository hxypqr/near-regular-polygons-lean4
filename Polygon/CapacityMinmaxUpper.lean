import Polygon.CapacityTrialOpen
import Polygon.CapacityTrials

/-! Every strict finite-dimensional bound on the completed space
can be transferred to a subspace of the original smooth trials.
Thus no change to the variational definition of eigenvalues is needed. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Module Maximal
open scoped Topology

variable {K : Body} {n : ℕ} {a : ℝ}

def linearFamily (u : Fin n → functions K) : (Fin n → ℝ) →ₗ[ℝ] functions K where
  toFun c := ∑ i, c i • u i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum,mul_smul]

lemma strict_smooth (u : Fin (n+1) → functions K)
    (h : Trial (inclusion K) a (fun i => trial K (u i))) : admissible K n a := by
  let L := linearFamily u
  let D := (functions K).subtype.comp L
  have hi (c : Fin (n+1) → ℝ) (hc : c ≠ 0) :
      Trials.energy (D c) < a * Trials.mass (D c) := by
    change Trials.energy (L c).val < a * Trials.mass (L c).val
    rw [← trial_energy,← trial_mass]
    change ‖trial K (∑ i, c i • u i)‖^2 < a * ‖inclusion K (trial K (∑ i, c i • u i))‖^2
    rw [map_sum]
    simp only [map_smul]
    exact h c hc
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro c hc
    by_contra hne
    have ht := hi c hne
    simp [hc,Trials.energy,Trials.mass] at ht
  refine ⟨LinearMap.range D,inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_pi,Fintype.card_fin]
  rintro _ ⟨c,rfl⟩
  refine ⟨(smooth_mem (L c)).cd,(smooth_mem (L c)).cp,(L c).property.2,?_⟩
  by_cases hc : c = 0
  · simp [hc]
  exact (hi c hc).le

theorem strict_admissible {v : Fin (n+1) → space K} (h : Trial (inclusion K) a v) :
    admissible K n a := by
  choose u hu using fun i => trial_dense (v i)
  let w : ℕ → Fin (n+1) → space K := fun j i => trial K (u i j)
  have hw : Tendsto w atTop (𝓝 v) := tendsto_pi_nhds.mpr hu
  obtain ⟨j,hj⟩ := h.approx hw
  exact strict_smooth (fun i => u i j) hj

end Polygon.Capacity.Dirichlet
