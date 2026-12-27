import Polygon.TailComplexMap

/-! Complexifying an orthonormal family preserves completeness. -/
noncomputable section
namespace Polygon.Tail.CX
open scoped InnerProductSpace
open Submodule

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma ortho {u : ℕ → H} (hu : Orthonormal ℝ u) :
    Orthonormal ℂ (fun i => realPart (u i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [pairing,orthonormal_iff_ite.mp hu]
  split <;> simp

lemma coord_zero (b : HilbertBasis ℕ ℝ H) (x : H) (hx : ∀ i, ⟪b i,x⟫_ℝ = 0) : x = 0 := by
  apply b.repr.injective
  ext i
  simp [b.repr_apply_apply,hx]

lemma dense (b : HilbertBasis ℕ ℝ H) :
    (span ℂ (Set.range fun i => realPart (b i)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h (i : ℕ) : pair (realPart (b i)) x = 0 :=
    hx _ (subset_span (Set.mem_range_self i))
  have hr (i : ℕ) : ⟪b i,x.re⟫_ℝ = 0 := by
    simpa [pair] using congrArg Complex.re (h i)
  have hi (i : ℕ) : ⟪b i,x.im⟫_ℝ = 0 := by
    simpa [pair] using congrArg Complex.im (h i)
  exact show x = 0 from ext (coord_zero b _ hr) (coord_zero b _ hi)

variable [CompleteSpace H]
def basis (b : HilbertBasis ℕ ℝ H) : HilbertBasis ℕ ℂ (CX H) :=
  HilbertBasis.mkOfOrthogonalEqBot (ortho b.orthonormal) (dense b)

@[simp] lemma basis_apply (b : HilbertBasis ℕ ℝ H) (i : ℕ) : basis b i = realPart (b i) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

end Polygon.Tail.CX
