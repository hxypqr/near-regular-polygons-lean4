import Polygon.HeatSpectrumClosed
import Polygon.Reference

/-! # The inverse problem directly for compact subsets of the Euclidean plane

Here the spectral data are defined on sets by the Dirichlet min-max
formula. The hypothesis on the reference body has been discharged.
Indices start at zero, so the j-th test uses dimension j + 1.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace Polygon

def dirichlet (K : Set Plane) (j : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ V : Submodule ℝ (Plane → ℝ),
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = j+1 ∧
    ∀ u ∈ V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ interior K ∧
      (∫ x : Plane, ‖fderiv ℝ u x‖ ^ 2) ≤ c * ∫ x : Plane, (u x) ^ 2}

theorem dirichlet_eq (K : Body) (j : ℕ) : dirichlet K.pts j = eigen K j := rfl

/-- Any convex competitor is allowed, including those with infinitely
many extreme points. Only the first body has a proximity condition. -/
theorem hear_near_regular (n : ℕ) (hn : 3 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P K : Set Plane,
      IsCompact P → Convex ℝ P → (interior P).Nonempty →
      (P.extremePoints ℝ).Finite → (P.extremePoints ℝ).ncard = n →
      (∃ e : Plane ≃ᵢ Plane,
        hausdorffDist (e '' P) (convexHull ℝ (range (vertex n))) < ε) →
      IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ j : ℕ, dirichlet P j = dirichlet K j) →
      ∃ e : Plane ≃ᵢ Plane, e '' P = K := by
  obtain ⟨R,hR⟩ := exists_regular hn
  obtain ⟨ε,hε,h⟩ := all_rigidity hn hR
  refine ⟨ε,hε,?_⟩
  rintro P K hP hp hi hf hw ⟨e,he⟩ hK hk hj hs
  let A : Body := ⟨P,hP,hp,hi⟩
  let D : Body := ⟨K,hK,hk,hj⟩
  rw [← hR.2] at he
  exact h A D ⟨hf,hw⟩ ((gap_le A R e).trans_lt he) hs

end Polygon
