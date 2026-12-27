import Polygon.OrbitSpatialRepresentative

/-! # Scalar trace terms confined to arbitrarily small neighborhoods of actual arrivals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}


theorem represented_trace (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) →
        (Fin (S.degree+1) → Plane) → ℝ, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab)
          (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)), 4 * Y.ε ≤ r ∧
          Y.ShortPair Z η ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
          Represented Y r Z ρ ∧
          ∀ {C D : Cutoff} (_ : Away C) (_ : Surrounds D C) (x : space N) (q : ℝ),
            Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
              Y.pruned r F Z C D x h s) := by
  classical
  obtain ⟨P,hp,r,hr,he⟩ := localized_scalar_trace h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ η hη
  let J (S : Window.Schedule (P.n+1)) := Fin (S.degree+1) → Plane
  let U (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin N) (X : J S) :=
    if Reference P r S e X then Metric.ball X (ρ S e X) else ∅
  have ho S e j : IsOpen (U S e j) := by
    unfold U
    split
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hc (S : Window.Schedule (P.n+1)) e (X : J S)
      (hx : ∀ i, X i ∈ outerRegion N (body hn hR 0) r)
      (hf : TimedFlights e (elapsed P S) X) : ∃ j, X ∈ U S e j := by
    have hu : Reference P r S e X := ⟨hx,hf⟩
    exact ⟨X,by rw [show U S e X = Metric.ball X (ρ S e X) from if_pos hu]
                exact Metric.mem_ball_self (hρ _ _ _ hu)⟩
  obtain ⟨Y,Z,F,hε,hs,hZ,hz,hc',hF⟩ := he J U ho hc η hη
  refine ⟨Y,Z,F,hε,hs,hZ,hz,?_,hF⟩
  intro S w hw
  obtain ⟨X,hX⟩ := hc' S w hw
  obtain ⟨V,hV⟩ := Y.realizes hw
  unfold U at hX
  split at hX
  next h => exact ⟨X,h,hX⟩
  exact (hX V hV).elim

end Polygon.Transfer.NormalForm.Sectors
