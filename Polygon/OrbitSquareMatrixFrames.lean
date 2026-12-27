import Polygon.OrbitSquareMatrixTaylor
import Polygon.OrbitSquareFrames

/-! From characteristic polynomials to the physical square frames.
No regularity of the labeling of the eigenvalues is required. -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Physical
open Square Square.Domain Filter Topology Transfer
variable {R : Body} {m n : ℕ} {hR : Regular 4 R} {hs : Selected m n}
  {B : Slice → MatrixSplit.Mat} {f g a t : Slice → ℝ}

/-- The two roots have indices i and i+1, including at the collision. -/
def MatrixFamily (hR : Regular 4 R) (hs : Selected m n) (B : Slice → MatrixSplit.Mat) :=
  MatrixSplit.Family B (roots (by decide) hR (start hR hs + 1))
    (roots (by decide) hR (start hR hs)) 0

theorem MatrixFamily.base (he : MatrixFamily hR hs B) :
    MatrixSplit.h (B 0) = 0 ∧ MatrixSplit.a (B 0) = 0 := by
  apply MatrixSplit.Family.collision he
  rw [roots_origin, roots_origin]
  exact (start_doublet hR hs _).mpr (Or.inr rfl)

theorem MatrixFamily.formula (he : MatrixFamily hR hs B) :
    ∀ᶠ x in 𝓝 (0:Slice), splitting (by decide) hR (start hR hs) x =
      MatrixSplit.h (B x) ^ 2 + MatrixSplit.a (B x) ^ 2 := by
  filter_upwards [he] with x hx
  exact hx.2.formula hx.1

theorem MatrixFamily.analytic (he : MatrixFamily hR hs B)
    (hd : ∀ i j, AnalyticAt ℝ (fun x => B x i j) 0) :
    AnalyticAt ℝ (splitting (by decide) hR (start hR hs)) 0 :=
  MatrixSplit.Family.analyticAt he hd

theorem MatrixFamily.along (he : MatrixFamily hR hs B) (x : Slice) :
    MatrixSplit.Family (fun u : ℝ => B (u • x))
      (fun u => roots (by decide) hR (start hR hs + 1) (u • x))
      (fun u => roots (by decide) hR (start hR hs) (u • x)) 0 := by
  have ht : Tendsto (fun u : ℝ => u • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun u : ℝ => u • x) by fun_prop).tendsto 0
  exact ht.eventually he

theorem MatrixFamily.even_frame (he : MatrixFamily hR hs B)
    (hf : InvariantGerm f) (hg : InvariantGerm g) (ha : InvariantGerm (MatrixSplit.a ∘ B))
    (ef : f 0 = variationB hR m n) (eg : g 0 = variationL hR m n)
    (hh : MatrixSplit.h ∘ B =ᶠ[𝓝 0] diagonalTerm f g) : EvenFrame hR hs := by
  refine ⟨f,g,MatrixSplit.a ∘ B,hf,hg,ha,ef,eg,he.base.2,?_⟩
  filter_upwards [he.formula, hh] with x hx hhx
  simp only [Function.comp_apply] at hhx ⊢
  rw [hx, hhx]

theorem MatrixFamily.odd_frame (he : MatrixFamily hR hs B)
    (hf : InvariantGerm f) (hg : InvariantGerm g)
    (ha : InvariantGerm a) (ht : InvariantGerm t)
    (ea : a 0 = variationD hR m n) (et : t 0 = coupling hR m n)
    (hh : MatrixSplit.h ∘ B =ᶠ[𝓝 0] diagonalTerm f g)
    (hc : MatrixSplit.a ∘ B =ᶠ[𝓝 0] crossTerm a t) : OddFrame hR hs := by
  refine ⟨f,g,a,t,hf,hg,ha,ht,ea,et,?_⟩
  filter_upwards [he.formula, hh, hc] with x hx hhx hcx
  simp only [Function.comp_apply] at hhx hcx
  rw [hx, hhx, hcx]

end Polygon.OrbitFactor.Quad.Physical
