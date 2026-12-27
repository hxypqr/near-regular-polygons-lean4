import Polygon.TailDiagonalBuild

/-! Invert a diagonal bounded operator using a uniform bound for
the reciprocals. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (b : HilbertBasis ℕ ℂ F)

omit [CompleteSpace F] in
lemma on_basis (T : F →L[ℂ] F) (h : ∀ i, T (b i) = b i) : T = 1 := by
  apply ContinuousLinearMap.ext_on (s := Set.range b)
  · rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,b.dense_span]
    rfl
  rintro _ ⟨i,rfl⟩
  exact h i

theorem diag_unit {c : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hn : ∀ i, c i ≠ 0)
    (hc : ∀ i, ‖(c i)⁻¹‖ ≤ M)
    (T : F →L[ℂ] F) (h : ∀ i, T (b i) = c i • b i) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ M := by
  obtain ⟨Y,hY⟩ := diagonal_exists b (fun i => (c i)⁻¹) M hM hc
  have h₁ : T * Y = 1 := by
    apply on_basis b
    intro i
    change T (Y (b i)) = _
    rw [hY,map_smul,h,inv_smul_smul₀ (hn i)]
  have h₂ : Y * T = 1 := by
    apply on_basis b
    intro i
    change Y (T (b i)) = _
    rw [h,map_smul,hY,smul_inv_smul₀ (hn i)]
  let u : (F →L[ℂ] F)ˣ := ⟨T,Y,h₁,h₂⟩
  refine ⟨u.isUnit,?_⟩
  change ‖Ring.inverse (u : F →L[ℂ] F)‖ ≤ M
  rw [Ring.inverse_unit]
  exact diagonal_norm b Y hM (fun i => ⟨_,hY i,hc i⟩)

end Polygon.Tail
