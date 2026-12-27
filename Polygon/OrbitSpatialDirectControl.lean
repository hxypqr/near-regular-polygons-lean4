import Polygon.OrbitSpatialDirectWalls
import Polygon.OrbitWordParamConeSlotPrepared

/-! # Joint tolerances for image expansion and integration over a moving polygon -/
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

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
open scoped ContDiff
variable {k : ℕ}


def DirectControl (hn : 3 ≤ N) (hR : Regular N R) (e : Fin (k+1) → Fin N)
    (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane) (d : ℝ) :=
  DirectWalls hn hR e T X d ∧ Beam.Prepared (beams e T X) d d

theorem Reference.control (h₅ : 5 ≤ N) {m : ℕ} {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (hm : 3 ≤ m)
    {P : Subdivision hn hR (∑ j, B.length j)} (hr : 0 < r)
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane} (h : Reference P r S e X)
    (hd : DirectArrival e (elapsed P S) X) :
    ∀ᶠ d in 𝓝 (0:ℝ), DirectControl hn hR e (elapsed P S) X d := by
  obtain ⟨ρ,d,hρ,hδ,hp⟩ := Beam.prepare h₅ (normal_data hn hR).self_of_nhds _
    (h.ordinary hr hd)
  filter_upwards [h.direct_walls h₅ B hm hr hd,eventually_lt_nhds hρ,
    eventually_lt_nhds hδ] with a ha h₁ h₂
  exact ⟨ha,hp.shrink h₁.le h₂.le⟩

end Polygon.Transfer.NormalForm.Sectors

