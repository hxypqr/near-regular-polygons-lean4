import Polygon.OrbitSpatialRadialAccuracy
import Polygon.OrbitHexWaveSommerfeldTwinDiscard
import Polygon.OrbitWordParamConeRadialDiscard

/-! # Common radius for eliminating every varying sheet in the trace -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}

variable {S : Window.Schedule (P.n+1)} {X : Fin (S.degree+1) → Plane}
    {e : Fin (S.degree+1) → Fin N} {l : Fin (S.degree+1) → Beam.Image}
    {d η : ℝ} {Y : Mesh P} {Z : Slab} {σ : Accuracy P}



theorem radial_control (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2) :
    ∃ a : ℝ, 0 < a ∧ RadialControl P r S e X a := by
  apply common_control
  intro l hl hc hv
  obtain ⟨i,hi⟩ := hv
  let G := CornerPlan.plan _ _ _ hl
  rcases hi with ⟨hi,hd⟩ | ⟨hj,hd⟩
  · by_cases hj : i+1 ∈ G.cuts
    · exact discard_twins h₅ ht hl hc hi hj
    exact discard_before h₅ ht hl hc hi hj hd
  · by_cases hi : i ∈ G.cuts
    · exact discard_twins h₅ ht hl hc hi hj
    exact discard_after h₅ ht hl hc hi hj hd

end Polygon.Transfer.NormalForm.Sectors

