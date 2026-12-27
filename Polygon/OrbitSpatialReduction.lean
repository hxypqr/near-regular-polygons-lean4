import Polygon.OrbitSpatialExterior

/-! # A uniform exterior reduction for every positive observation time -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)


theorem observed_exterior {m k : ℕ} [NeZero m] (B : CircuitFamily N m k)
    {P : Subdivision hn hR B.L} (Y : Mesh P) (H : Y.ClearMesh r)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (x : space N) (q : ℝ) :
    Rate q (fun h s => B.unscaled C hn hR h (s • x) -
      Y.exteriorTrace b r (adjusted_away B hc) hd.away x h s) := by
  simp_rw [observed B hn hR hc]
  exact Y.exterior_rate b H (adjusted_away B hc) hd x q

end Mesh

theorem exterior_reduction (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ (P : Subdivision hn hR L) (Y : Mesh P) (r : ℝ),
      P.t < δ ∧ 0 < r ∧ 4*Y.ε ≤ r ∧ Y.ClearMesh r ∧
      (∀ i, ¬ Y.nearTip r i → ∀ x ∈ Y.A.supports i, InteriorCut N (r/2) x) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
        (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
        Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
          Y.exteriorTrace b r hc hd.away x h s) := by
  obtain ⟨P,hp,r,hr,he⟩ := clear_meshes h₅ hn hR hL hδ
  obtain ⟨Y,hY,_,_,hh⟩ := he (r/4) (by positivity)
  have hε : 4*Y.ε ≤ r := by linarith
  exact ⟨P,Y,r,hp,hr,hε,hh,fun _ hi _ hx => Y.far_support hε hi hx,
    fun b _ _ hc hd x q => Y.exterior_rate b hh hc hd x q⟩

end Polygon.Transfer.NormalForm.Sectors
