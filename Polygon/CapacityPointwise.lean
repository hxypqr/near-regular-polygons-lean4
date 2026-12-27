import Polygon.StrictSpace

/-! Bounded pointwise linear maps on whole-plane L². -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set
open scoped Topology ENNReal

abbrev Fields (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure Plane)

theorem pointwise_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Plane → E → F) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ u : Fields E, AEStronglyMeasurable (fun x => a x (u x)) volume)
    (ha : ∀ x u v, a x (u+v) = a x u + a x v)
    (hs : ∀ x (r : ℝ) u, a x (r • u) = r • a x u)
    (hb : ∀ x u, ‖a x u‖ ≤ C * ‖u‖) :
    ∃ T : Fields E →L[ℝ] Fields F, ‖T‖ ≤ C ∧ ∀ u : Fields E, ∀ᵐ x ∂volume, T u x = a x (u x) := by
  have h (u : Fields E) : MemLp (fun x => a x (u x)) 2 volume :=
    (Lp.memLp u).of_le_mul (hm u) (Eventually.of_forall fun x => hb _ _)
  let T (u : Fields E) := (h u).toLp _
  have he (u : Fields E) : ∀ᵐ x ∂volume, T u x = a x (u x) := (h u).coeFn_toLp
  let S : Fields E →ₗ[ℝ] Fields F :=
    { toFun := T
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [he (u+v),he u,he v,Lp.coeFn_add u v,Lp.coeFn_add (T u) (T v)]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₅,h₄,Pi.add_apply,Pi.add_apply,h₂,h₃,ha]
      map_smul' := by
        intro r u
        change T (r • u) = r • T u
        apply Lp.ext
        filter_upwards [he (r • u),he u,Lp.coeFn_smul r u,Lp.coeFn_smul r (T u)]
          with x h₁ h₂ h₃ h₄
        rw [h₁,h₄,h₃,Pi.smul_apply,Pi.smul_apply,h₂,hs] }
  have hnorm (u : Fields E) : ‖S u‖ ≤ C * ‖u‖ := by
    change ‖T u‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he u] with x hx
    rw [hx]
    exact hb _ _
  exact ⟨S.mkContinuous C hnorm,LinearMap.mkContinuous_norm_le S hC hnorm,he⟩

end Polygon.Capacity.Dirichlet
