import Polygon.CapacityModes
import Polygon.CapacityRellich
import Polygon.CapacityAmbient

/-! A common ambient Hilbert model supplies the complete set of moving
weak inverse and compactness data, uniformly for nested domains. -/
noncomputable section
namespace Polygon.Capacity
open Filter Real
open scoped RealInnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : ℕ → ℕ → ℝ}

structure Spaces (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : ℕ → ℕ → ℝ) where
  inclusion : V →L[ℝ] H
  compact : IsCompactOperator inclusion
  outer : ∀ i, Modes inclusion (x i)
  inner : ∀ i, Modes inclusion (y i)
  nested : ∀ i, (inner i).space ≤ (outer i).space
  tests : Submodule ℝ V
  exhausted : ∀ v ∈ tests, ∀ᶠ i in atTop, v ∈ (inner i).space
  outside : ℕ → Set H
  closed : ∀ n, IsClosed (outside n)
  support : ∀ n, ∀ᶠ i in atTop, ∀ v ∈ (outer i).space, inclusion v ∈ outside n
  zero_extension : ∀ v, (∀ n, inclusion v ∈ outside n) → v ∈ tests.topologicalClosure

variable [CompleteSpace H]

lemma Modes.mode {ι : V →L[ℝ] H} {x : ℕ → ℝ} (D : Modes ι x) (j : ℕ) :
    x j • D.solve (D.u j) = √(x j) • (D.basis j : V) := by
  letI := D.complete
  have he : D.inc.adjoint (D.inc (D.basis j)) = (x j)⁻¹ • D.basis j := by
    apply ext_inner_right ℝ
    intro v
    rw [D.inc.adjoint_inner_left,D.inverse_equation,real_inner_smul_left]
  change x j • D.space.subtypeL (D.inc.adjoint (D.u j)) = _
  rw [u,map_smul,he,map_smul,map_smul,smul_comm,smul_inv_smul₀ (D.positive j).ne']
  rfl

namespace Spaces
variable (S : Spaces H V x y)

def pair (i : ℕ) : Pair H V (x i) (y i) := (S.outer i).pair (S.inner i) (S.nested i)

lemma mode (i j : ℕ) : x i j • (S.pair i).q ((S.pair i).u j) =
    √(x i j) • ((S.outer i).basis j : V) := (S.outer i).mode j

variable [CompleteSpace V] [TopologicalSpace.SeparableSpace V]

def data : CompactInput S.pair :=
  CompactInput.of_embedding S.inclusion S.compact (fun _ => rfl) S.tests S.exhausted
    S.outside S.closed S.support S.zero_extension

theorem op_zero : Tendsto (fun i => ‖(S.pair i).D‖) atTop (𝓝 0) :=
  S.data.op_zero

end Spaces
end Polygon.Capacity
