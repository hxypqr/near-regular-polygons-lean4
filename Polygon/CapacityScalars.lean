import Polygon.CapacityMultiplier

/-! The real algebra of continuous functions acts by bounded symmetric
multiplication operators on the ambient vector fields. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set
open scoped RealInnerProductSpace

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {e : Plane → Ω}

theorem scalar_action (he : Measurable e) :
    ∃ T : C(Ω,ℝ) →ₗ[ℝ] (Strict.Vector →L[ℝ] Strict.Vector),
      (∀ f, ‖T f‖ ≤ ‖f‖) ∧
      (∀ f u v, ⟪T f u,v⟫ = ⟪u,T f v⟫) ∧
      (∀ f u, ∀ᵐ x ∂volume, T f u x = f (e x) • u x) := by
  have hex (f : C(Ω,ℝ)) := scalar_mul Plane (f.continuous.measurable.comp he)
    (norm_nonneg f) (fun x => f.norm_coe_le_norm (e x))
  choose T hT ht using hex
  let S : C(Ω,ℝ) →ₗ[ℝ] (Strict.Vector →L[ℝ] Strict.Vector) :=
    { toFun := T
      map_add' := by
        intro f g
        ext1 u
        change T (f+g) u = T f u + T g u
        apply Lp.ext
        filter_upwards [ht (f+g) u,ht f u,ht g u,Lp.coeFn_add (T f u) (T g u)]
          with x h₁ h₂ h₃ h₄
        rw [h₁,h₄,Pi.add_apply,h₂,h₃]
        exact add_smul _ _ _
      map_smul' := by
        intro r f
        ext1 u
        change T (r • f) u = r • T f u
        apply Lp.ext
        filter_upwards [ht (r • f) u,ht f u,Lp.coeFn_smul r (T f u)] with x h₁ h₂ h₃
        rw [h₁,h₃,Pi.smul_apply,h₂]
        exact mul_smul r (f (e x)) (u x) }
  refine ⟨S,hT,?_,ht⟩
  intro f u v
  change ⟪T f u,v⟫ = ⟪u,T f v⟫
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht f u,ht f v] with x h₁ h₂
  rw [h₁,h₂,real_inner_smul_left,real_inner_smul_right]

end Polygon.Capacity.Dirichlet
