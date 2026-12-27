import Polygon.CapacityPointwise

/-! Actual scalar multiplication and multiplication by the gradient of
a compactly supported smooth real function. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set

lemma bounded_compact {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport f) from hs).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M,le_max_left ..,?_⟩
  intro p
  by_cases hp : p ∈ tsupport f
  · exact (hM p hp).trans (le_max_right ..)
  rw [image_eq_zero_of_notMem_tsupport hp,norm_zero]
  exact le_max_left ..

lemma scalar_mul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → ℝ} {C : ℝ} (hm : Measurable f) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ T : Fields E →L[ℝ] Fields E, ‖T‖ ≤ C ∧
      ∀ u : Fields E, ∀ᵐ x ∂volume, T u x = f x • u x := by
  apply pointwise_map (fun x u => f x • u) _ hC
  · intro u
    exact (hm.stronglyMeasurable.smul (Lp.stronglyMeasurable u)).aestronglyMeasurable
  · exact fun _ _ _ => smul_add _ _ _
  · exact fun _ _ _ => smul_comm _ _ _
  intro x u
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

lemma vector_mul {g : Plane → Plane} {C : ℝ} (hm : Measurable g)
    (hC : 0 ≤ C) (hb : ∀ x, ‖g x‖ ≤ C) :
    ∃ T : Strict.Scalar →L[ℝ] Strict.Vector, ‖T‖ ≤ C ∧
      ∀ u : Strict.Scalar, ∀ᵐ x ∂volume, T u x = u x • g x := by
  apply pointwise_map (fun x (u : ℝ) => u • g x) _ hC
  · intro u
    exact ((Lp.stronglyMeasurable u).smul hm.stronglyMeasurable).aestronglyMeasurable
  · exact fun _ _ _ => add_smul _ _ _
  · exact fun _ _ _ => smul_assoc _ _ _
  intro x u
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

structure Multiplier (f : Plane → ℝ) where
  scalar : Strict.Scalar →L[ℝ] Strict.Scalar
  vector : Strict.Vector →L[ℝ] Strict.Vector
  deriv : Strict.Scalar →L[ℝ] Strict.Vector
  scalar_eq : ∀ u, ∀ᵐ x ∂volume, scalar u x = f x * u x
  vector_eq : ∀ u, ∀ᵐ x ∂volume, vector u x = f x • u x
  deriv_eq : ∀ u, ∀ᵐ x ∂volume, deriv u x = u x • Strict.grad f x

theorem multiplier {f : Plane → ℝ} (hf : Trials.Smooth f) : Nonempty (Multiplier f) := by
  have hc : Continuous (Strict.grad f) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hf.cd.continuous_fderiv (by simp))
  have hs : HasCompactSupport (Strict.grad f) :=
    (hf.cp.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (by simp)
  obtain ⟨C,hC,h₁⟩ := bounded_compact hf.cd.continuous hf.cp
  obtain ⟨L,hL,h₂⟩ := bounded_compact hc hs
  obtain ⟨S,_,hS⟩ := scalar_mul ℝ hf.cd.continuous.measurable hC h₁
  obtain ⟨T,_,hT⟩ := scalar_mul Plane hf.cd.continuous.measurable hC h₁
  obtain ⟨D,_,hD⟩ := vector_mul hc.measurable hL h₂
  exact ⟨⟨S,T,D,hS,hT,hD⟩⟩

end Polygon.Capacity.Dirichlet
