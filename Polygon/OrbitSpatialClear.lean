import Polygon.OrbitSpatialGap
import Polygon.OrbitSpatialCandidate

/-! # Open covers respecting the isolation of every corner passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


def Flights (e : Fin (n+1) → Fin N) (t : ℝ) (x : Fin (n+1) → Plane) :=
  ∀ i, Flight (e i) (x (previous i)) (x i) t

def Clear (N : ℕ) [NeZero N] (r : ℝ) (x : Fin (n+1) → Plane) :=
  ∀ i, InteriorCut N r (x (previous i)) ∨ InteriorCut N r (x i)

lemma clear_open (N : ℕ) [NeZero N] (r : ℝ) :
    IsOpen {x : Fin (n+1) → Plane | Clear N r x} := by
  simp only [Clear,setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  have hh (j : Fin (n+1)) : Continuous fun x : Fin (n+1) → Plane => x j :=
    continuous_apply j
  exact ((interiorCut_open N r).preimage (hh (previous i))).union
    ((interiorCut_open N r).preimage (hh i))

lemma clear_flights (ht : t ∉ tipTimes N) :
    ∃ r : ℝ, 0 < r ∧ ∀ e : Fin (n+1) → Fin N, ∀ x, Flights e t x → Clear N r x := by
  obtain ⟨r,hr,h⟩ := tip_gap ht
  exact ⟨r,hr,fun _ _ hf i => h _ _ _ (hf i)⟩

end Polygon.Transfer.NormalForm.Sectors
