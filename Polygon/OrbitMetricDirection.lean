import Mathlib

/-! # Finitely many test directions suffice

A finite family of vectors detects every tuple of differences with a
uniform positive lower bound. The directions need not have norm one
because their norms enter only the final constant.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Finset

variable {G V : Type} [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem avoid (u : G → V) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ v : V, ∀ i, 0 < |inner ℝ v (u i)| := by
  let K := fun i => LinearMap.ker (innerₗ V (u i))
  have hk (i : G) : K i ≠ ⊤ := by
    intro he
    have h : u i ∈ K i := he.symm ▸ Submodule.mem_top
    have hz : inner ℝ (u i) (u i) = 0 := h
    rw [real_inner_self_eq_norm_sq,hu] at hz
    norm_num at hz
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hk
  refine ⟨v,fun i => ?_⟩
  rw [real_inner_comm]
  exact abs_pos.mpr (hv i)

private theorem min_pos {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c < f i := by
  rcases s.eq_empty_or_nonempty with he|hne
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image s f hne
  exact ⟨f i/2,half_pos (h _ hi),fun j hj => (half_lt_self (h _ hi)).trans_le (hm j hj)⟩

theorem directions (G V : Type) [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ (S : Finset V) (c : ℝ), 0 < c ∧
      ∀ w : G → V, (∀ i, w i ≠ 0) → ∃ v ∈ S, ∀ i, c * ‖w i‖ ≤ |inner ℝ v (w i)| := by
  classical
  let I := V × {r : ℝ // 0 < r}
  let U := fun a : I => {u : G → V | ∀ i, a.2.val < |inner ℝ a.1 (u i)|}
  have ho (a : I) : IsOpen (U a) := by
    simp only [U,Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
        ((continuous_const.inner (continuous_apply i)).abs))
  let T := {u : G → V | ∀ i, ‖u i‖ = 1}
  have ht : IsCompact T := by
    simpa [T,Metric.mem_sphere] using
      (isCompact_pi_infinite (s := fun _ : G => Metric.sphere (0:V) 1)
        fun _ => isCompact_sphere _ _)
  have hs : T ⊆ ⋃ a, U a := by
    intro u hu
    obtain ⟨v,hv⟩ := avoid u hu
    obtain ⟨c,hc,h⟩ := min_pos univ _ (fun i _ => hv i)
    exact Set.mem_iUnion.mpr ⟨(v,⟨c,hc⟩),fun i => h i (mem_univ _)⟩
  obtain ⟨s,h⟩ := ht.elim_finite_subcover U ho hs
  obtain ⟨c,hc,hc'⟩ := min_pos s (fun a => a.2.val) (fun a _ => a.2.property)
  refine ⟨s.image Prod.fst,c,hc,?_⟩
  intro w hw
  let u := fun i => ‖w i‖⁻¹ • w i
  have hu : u ∈ T := by
    intro i
    have hp := norm_pos_iff.mpr (hw i)
    rw [show u i = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (h hu)
  obtain ⟨has,hv⟩ := Set.mem_iUnion.mp ha
  refine ⟨a.1,mem_image_of_mem _ has,fun i => ?_⟩
  have h' := ((hc' _ has).trans (hv i)).le
  have hp := norm_pos_iff.mpr (hw i)
  simp only [u,inner_smul_right,abs_mul,abs_inv,abs_norm] at h'
  exact (le_div_iff₀ hp).mp (by simpa only [div_eq_inv_mul] using h')

end OrbitMetric
end Polygon
