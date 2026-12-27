import Polygon.CapacityModeConvergence
import Polygon.CapacityModeRotation
import Polygon.BridgeGroundPlanar
import Polygon.BridgeTraceData

/-! # Boundary coordinates of the actual limiting modes -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Topology SideKernel Clusters CornerRate.Kernel
variable {n : ℕ} [NeZero n] {A R : Body} {P K : ℕ → Body} {F : Family A R P K}
    {M : LimitModes R}

def LimitModes.field (M : LimitModes R) (j : ℕ) (x : Plane) :=
  ∑ k ∈ modeBlock R j, M.c j k * extended R k x

lemma LimitModes.field_eq (M : LimitModes R) (j : ℕ) {x : Plane} (hx : x ∈ interior R.pts) :
    M.field j x = M.rep j x := by
  unfold field rep
  exact Finset.sum_congr rfl fun k _ => by rw [(extension R k).equal hx]

lemma Converging.field_pos (C : Converging F M) (p : Plane) (hp : p ∈ interior R.pts) :
    0 < M.field 0 p := by
  rw [M.field_eq 0 hp,M.rep_ground]
  exact C.ground_pos p hp

lemma Converging.field_tends (C : Converging F M) (j : ℕ)
    (p : Plane) (hp : p ∈ interior R.pts) :
    Tendsto (fun k => C.u k j p) atTop (𝓝 (M.field j p)) := by
  rw [M.field_eq j hp]
  exact C.tends j p

theorem Converging.boundary (C : Converging F M) (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ b : ℕ → Boundary R → ℝ, Rotates (eigen R) (canonical hn hR) b ∧
      ∀ j x, PlanarValue R x.val (M.field j) (M.field 0) (b j x) := by
  refine ⟨M.rotate (canonical hn hR),
    M.rotates (fun j => ((canonical_traces hn hR).cont j).measurable),?_⟩
  intro j x
  have h₀ : M.field 0 = fun p => M.c 0 0 * extended R 0 p := by
    funext p
    rw [LimitModes.field,modeBlock_zero,Finset.sum_singleton]
  rw [h₀]
  exact (canonical_traces hn hR).planar_combo x _ _ _ C.ground_pos

end Polygon.Capacity.Dirichlet
