import Polygon.OrbitSpatialAngularPair

/-! # Apply the two-factor estimate at an arbitrary cut, including the cyclic join -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {n : ℕ}

def ControlledWord (R M : ℝ) (X : Fin n → Op) :=
  ∀ i, ‖X i‖ ≤ R ∧ Square (X i) M

def total (b : HilbertBasis ι ℂ Ambient) (X : Fin n → Op) :=
  spatialTrace b (List.ofFn X).prod

theorem ControlledWord.shift (b : HilbertBasis ι ℂ Ambient)
    {X : Fin (m+1) → Op} (hx : ControlledWord R M X) (i : Fin (m+1)) :
    total b X = total b (fun j => X (i+j)) := by
  have hh : QuadraticBound (List.ofFn X) := by
    intro A ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨M,(hx j).2⟩
  unfold total
  rw [trace_rotate b hh i.val,rotate_factors]

theorem pair (b : HilbertBasis ι ℂ Ambient)
    {X Y : Fin (m+4) → Op} (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hx : ControlledWord R M X) (hy : ControlledWord R M Y) (i : Fin (m+4))
    (he : ∀ j, j ≠ i → j ≠ i+1 → X j = Y j) :
    ‖total b X - total b Y‖ ≤ ‖X i * X (i+1) - Y i * Y (i+1)‖ * cost m R M := by
  rw [hx.shift b i,hy.shift b i]
  simpa only [total,add_zero] using head_pair b (fun j => X (i+j)) (fun j => Y (i+j)) hr hm
    (fun j => hx _) (fun j h₀ h₁ => he _ (by simpa using h₀)
      (fun h => h₁ (add_left_cancel h)))

end Polygon.Transfer.NormalForm.Sectors.Angular
