import Polygon.OrbitSpatialAngularAdjacent
import Polygon.OrbitRouteMarkedBlocks

/-! # A local operator test at the marked indices of the original word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

open CutOrder

variable {n : ℕ} [NeZero n] {s : Finset (Fin n)}

set_option maxHeartbeats 700000 in
theorem marked (hs : s.card = m+4) (X : Fin n → Op)
    (U V : Fin (m+4) → Op) (hh : 0 < h) (hr : 1 ≤ R)
    (ht : ∀ i, ‖(follow hs X i).prod‖ ≤ R)
    (hu : ∀ i, ‖U i‖ ≤ 1) (hv : ∀ i, ‖V i‖ ≤ 1)
    (hd : ∀ i, ‖X (atSlot hs i)‖ ≤ R ∧ Square (X (atSlot hs i)) (R/h))
    (hg : ∀ i, let Z := U i * X (atSlot hs i) * V i
      ‖Z‖ ≤ R*h^angleExponent (m+3) ∧ Square Z (R*h^(2*angleExponent (m+3)-1)))
    (ha : Adjacent (fun i => X (atSlot hs i)) (fun i => (follow hs X i).prod) U V
      (R*h^(target (m+3)+1))) : Truncation (m+3) h (R^3) (List.ofFn X) := by
  let J := fun i => X (atSlot hs i)
  let T := fun i => (follow hs X i).prod
  have h₀ : 0 ≤ R/h := div_nonneg (zero_le_one.trans hr) hh.le
  refine ⟨m,rfl,(atSlot hs 0).val,CutOrder.block hs X,(fun i => J i * V i * T i),
    (fun i => U i * J i * V i * T i),rotate_blocks hs X,?_,?_,?_,
    ha.input hr (by positivity) ht hv,ha.output hr (by positivity) ht hu hv,?_⟩
  · intro i
    exact attach_full hr hh (ht i) (hd i).1 (hd i).2
  · intro i
    exact attach_full hr hh (ht i) (clip_right (hv i) (hd i).1)
      (right_square (hv i) h₀ (hd i).2)
  · intro i
    exact attach_full hr hh (ht i) (clip_right (hv i) (clip_left (hu i) (hd i).1))
      (right_square (hv i) h₀ (left_square (hu i) h₀ (hd i).2))
  · intro i
    exact attach hr (by positivity) (by positivity) (ht i) (hg i).1 (hg i).2

end Polygon.Transfer.NormalForm.Sectors.Angular
