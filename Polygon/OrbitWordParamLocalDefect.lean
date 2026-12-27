import Polygon.OrbitWordParamModePartition
import Polygon.OrbitWordParamWaveFactor
import Polygon.OrbitWordParamSideMode

/-! # From local wave equations to the scheduled active-mode test -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

/-- Local propagators are only differentiated on the actual localized
input modes. No operator-norm differentiation of an unbounded generator. -/
structure Branch (K : Body) (a : Step) (j : ℕ) extends Partition K a where
  T : ℝ → Fin a.count → Operators (Mass K)
  v : ℝ → Fin a.count → Mass K
  b : ℝ → Fin a.count → Mass K
  initial : ∀ i, T 0 i (toPartition.piece j i) = toPartition.piece j i
  first : ∀ t ∈ Set.Icc 0 a.dt, ∀ i,
    HasDerivWithinAt (fun y => T y i (toPartition.piece j i)) (v t i) (Set.Icc 0 a.dt) t
  second : ∀ t ∈ Set.Icc 0 a.dt, ∀ i,
    HasDerivWithinAt (fun y => v y i) (b t i) (Set.Icc 0 a.dt) t

namespace Branch
variable {K : Body} {a : Step} {j : ℕ} (V : Branch K a j)

def path (t : ℝ) : Mass K := ∑ i, V.T t i (V.toPartition.piece j i)
def velocity (t : ℝ) : Mass K := ∑ i, V.v t i
def acceleration (t : ℝ) : Mass K := ∑ i, V.b t i

theorem starts : V.path 0 = basis K j := by
  simp only [path,V.initial,V.toPartition.resolution]

theorem derivative (t : ℝ) (ht : t ∈ Set.Icc 0 a.dt) :
    HasDerivWithinAt V.path (V.velocity t) (Set.Icc 0 a.dt) t :=
  HasDerivWithinAt.fun_sum (A := fun i y => V.T y i (V.toPartition.piece j i))
    (fun i _ => V.first t ht i)

theorem derivative2 (t : ℝ) (ht : t ∈ Set.Icc 0 a.dt) :
    HasDerivWithinAt V.velocity (V.acceleration t) (Set.Icc 0 a.dt) t :=
  HasDerivWithinAt.fun_sum (A := fun i y => V.v y i) (fun i _ => V.second t ht i)

def Ends (A : LocalStep K) : Prop :=
  ∀ i, V.T a.dt i (V.toPartition.piece j i) = A a i (basis K j)

lemma ends {A : LocalStep K} (h : V.Ends A) :
    V.path a.dt = A.recombine a (basis K j) := by
  rw [path,LocalStep.recombine,_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The local equation uses the Laplacian on the incident variable.
Its residual is defined on the graph, independent of an extension. -/
def defect (t : ℝ) (i : Fin a.count) := V.b t i + V.T t i (V.toPartition.lap j i)

lemma defect_eq {i : Fin a.count} {z : Mass K} (hz : Graph (V.toPartition.piece j i) z)
    (t : ℝ) : V.defect t i = V.b t i + V.T t i z := by
  rw [defect,(V.toPartition.positive j i).unique hz]

def mismatch : ℝ := ‖V.velocity 0 + ((speed K j:ℂ)*Complex.I) • basis K j‖

def LocalBound (η : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 a.dt, ∃ B : Operators (Mass K),
    ‖∑ i, V.defect t i‖ + ‖∑ i, (V.T t i - B) (V.toPartition.source j i)‖ ≤ η

theorem wave {A : LocalStep K} (h : V.Ends A) {η ε : ℝ} (hp : 0 ≤ η)
    (hb : V.LocalBound η) (hc : V.mismatch + a.dt * η ≤ ε) :
    A.Wave j a ε := by
  refine ⟨V.path,V.velocity,V.acceleration,V.mismatch,η,hp,hc,V.starts,V.ends h,
    ?_,V.derivative,V.derivative2,?_⟩
  · rw [V.starts]
    exact le_rfl
  intro t ht
  obtain ⟨B,he⟩ := hb t ht
  rw [acceleration,path,V.toPartition.assembly j (V.T t) B (V.b t)]
  exact (norm_sub_le _ _).trans he

end Branch

end DirichletMode

end Polygon.Transfer.NormalForm
