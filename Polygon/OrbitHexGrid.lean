import Polygon.OrbitHexRows

/-! # A finite test for hexagonal frame coverage

The projection of a homogeneous power belongs to the candidate
span for every covector once it does for the finite simplex grid. -/
noncomputable section
namespace Polygon
namespace Hexagon
open Module Wave

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup U] [Module ℝ U] {n : ℕ} (P : Presentation E U n)

theorem grid_coverage (d : ℕ) (S : Submodule ℝ U)
    (h : ∀ i : Wave.Index (Dual ℝ E) d, P.project (power d (point _ i)) ∈ S)
    (ξ : Dual ℝ E) : P.project (power d ξ) ∈ S := by
  by_contra he
  obtain ⟨L,hL,hk⟩ := Submodule.exists_le_ker_of_notMem he
  apply hL
  let f := symbol (L.comp P.project) d
  obtain ⟨μ,hμ⟩ := finite_samples (LinearMap.proj ξ : Dual ℝ (Dual ℝ E → ℝ)) d
  have heq := hμ f (symbol_degree _ _)
  have h₀ : (fun j : Wave.Index (Dual ℝ E) d => f (point _ j)) = 0 :=
    funext fun j => hk (h j)
  rw [h₀,map_zero] at heq
  exact heq.symm

def sampled_frame (u v : ∀ i, Fin (width i) → U)
    (h : ∀ (i : Fin 6) (j : Wave.Index (Dual ℝ E) (i.val+1)),
      P.project (power (i.val+1) (point _ j)) ∈
      Submodule.span ℝ (Set.range (u i) ∪ Set.range (v i))) : Frame P where
  realPart := u
  imagPart := v
  covers i := grid_coverage P (i.val+1) _ (h i)

end Hexagon
end Polygon
