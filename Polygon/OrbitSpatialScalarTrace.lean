import Polygon.OrbitSpatialPruned
import Polygon.OrbitSpatialPlateau

/-! # A localized scalar trace at one or two time steps in each chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}



theorem localized_scalar_trace (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (J : Window.Schedule (P.n+1) → Type)
        (U : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) →
          J S → Set (Fin (S.degree+1) → Plane)),
        (∀ S e j, IsOpen (U S e j)) →
        (∀ (S : Window.Schedule (P.n+1)) e (x : Fin (S.degree+1) → Plane), (∀ i, x i ∈ outerRegion N (body hn hR 0) r) →
          TimedFlights e (elapsed P S) x → ∃ j, x ∈ U S e j) →
        ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab)
          (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)), 4 * Y.ε ≤ r ∧
          Y.ShortPair Z η ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
          localizedCover Y r Z J U ∧
          ∀ {C D : Cutoff} (_ : Away C) (_ : Surrounds D C) (x : space N) (q : ℝ),
            Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
              Y.pruned r F Z C D x h s) := by
  obtain ⟨P,hp,r,hr,he⟩ := simultaneous_meshes h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro J U ho hc η hη
  obtain ⟨Y,Z,hε,hs,hc,hZ,hz,hu⟩ := he J U ho hc η hη
  obtain ⟨F,hF⟩ := Y.pruned_rate hc hz
  exact ⟨Y,Z,F,hε,hs,hZ,hz,hu,hF⟩

end Polygon.Transfer.NormalForm.Sectors
