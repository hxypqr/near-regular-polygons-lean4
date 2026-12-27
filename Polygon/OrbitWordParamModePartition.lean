import Polygon.OrbitWordParamModeGraph

/-! # Exact cancellation of the localized Laplace sources over a spatial cover -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

/-- The spatial masks are real smooth cutoffs on the body. They can be
arbitrary measurable contractions off the body. -/
structure Partition (K : Body) (a : Step) where
  χ : Fin a.count → Plane → ℝ
  cut : ∀ i, Cut (χ i)
  agrees : ∀ i, (cut i).Matches K (a.cuts.mask i)

namespace Partition
variable {K : Body} {a : Step} (P : Partition K a) (j : ℕ)

def piece (i : Fin a.count) : Mass K := (P.cut i).mode K j
def source (i : Fin a.count) : Mass K := (P.cut i).error K j
def lap (i : Fin a.count) : Mass K := (eigen K j:ℂ) • P.piece j i + P.source j i

theorem positive (i : Fin a.count) : Graph (P.piece j i) (P.lap j i) :=
  (P.cut i).graph K j

theorem piece_eq (i : Fin a.count) :
    P.piece j i = (a.cuts.mask i).op K (basis K j) :=
  ((P.cut i).apply_mask K j (P.agrees i)).symm

theorem resolution : ∑ i, P.piece j i = basis K j := by
  simp_rw [P.piece_eq]
  rw [← _root_.sum_apply,a.cuts.sum]
  rfl

theorem lap_resolution : ∑ i, P.lap j i = (eigen K j:ℂ) • basis K j := by
  refine Graph.unique ?_ (graph_mode K j)
  intro k
  rw [inner_sum]
  conv_rhs => rw [← P.resolution j,inner_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => P.positive j i k

/-- Cancellation in L² holds in the presence of corners or open sides. -/
theorem cancel : ∑ i, P.source j i = 0 := by
  have h := P.lap_resolution j
  simp only [lap,Finset.sum_add_distrib,← Finset.smul_sum,P.resolution] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem subtract_common (A : Fin a.count → Operators (Mass K)) (B : Operators (Mass K)) :
    ∑ i, A i (P.source j i) = ∑ i, (A i - B) (P.source j i) := by
  simp only [_root_.sub_apply,Finset.sum_sub_distrib,← map_sum,P.cancel,map_zero,sub_zero]

/-- The residual after summing the local propagators can be tested using
the positive Dirichlet Laplacian on each input. Only differences of the
local models act on the cutoff derivatives. -/
theorem assembly (A : Fin a.count → Operators (Mass K)) (B : Operators (Mass K))
    (b : Fin a.count → Mass K) :
    (∑ i, b i) + (eigen K j:ℂ) • (∑ i, A i (P.piece j i)) =
      (∑ i, (b i + A i (P.lap j i))) - ∑ i, (A i - B) (P.source j i) := by
  rw [← P.subtract_common]
  simp only [lap,map_add,map_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  abel

end Partition

end DirichletMode

end Polygon.Transfer.NormalForm
