import Polygon.Basic

/-! Extend an operator controlled by the scalar norm, using the
orthogonal projection onto the closed scalar range. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Metric Set

theorem factor_bounded {V H E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : V →ₗ[ℝ] H) (T : V →ₗ[ℝ] E) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x, ‖T x‖ ≤ L * ‖ι x‖) :
    ∃ B : H →L[ℝ] E, ‖B‖ ≤ L ∧ ∀ x, B (ι x) = T x := by
  let S := ι.range.topologicalClosure
  haveI : CompleteSpace S := by
    haveI : IsClosed (S : Set H) := ι.range.isClosed_topologicalClosure
    exact IsClosed.completeSpace_coe
  let e := ι.codRestrict S (fun x => ι.range.le_topologicalClosure (LinearMap.mem_range_self _ x))
  have hd : DenseRange e := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx : x.val ∈ closure (ι.range : Set H) := x.property
    obtain ⟨y,⟨u,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨e u,mem_range_self u,hy⟩
  refine ⟨(T.extendOfNorm e).comp S.orthogonalProjectionOnto,?_,?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hL (fun x => ?_)
    exact (LinearMap.norm_extendOfNorm_apply_le hd L h (S.orthogonalProjectionOnto x)).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le x) hL)
  intro x
  have he : S.orthogonalProjectionOnto (ι x) = e x := by
    apply Subtype.ext
    exact S.starProjection_eq_self_iff.mpr (e x).property
  rw [ContinuousLinearMap.comp_apply,he]
  exact LinearMap.extendOfNorm_eq hd ⟨L,h⟩ x

end Polygon.Capacity.Dirichlet
