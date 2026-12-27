import Polygon.OrbitSpatialScalarTrace
import Polygon.OrbitRouteTimedTest
import Polygon.OrbitHexWaveSommerfeldSlotDiagonal

/-! # Choose an actual flight configuration for each surviving summand -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}



def Reference (P : Subdivision hn hR L) (r : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (X : Fin (S.degree+1) → Plane) :=
  (∀ i, X i ∈ outerRegion N (body hn hR 0) r) ∧ TimedFlights e (elapsed P S) X

def Represented (Y : Mesh P) (r : ℝ) (Z : Slab)
    (ρ : ∀ S : Window.Schedule (P.n+1),
      (Fin (S.degree+1) → Fin N) → (Fin (S.degree+1) → Plane) → ℝ) :=
  ∀ S, ∀ w ∈ Y.surviving r Z S, ∃ X,
    Reference P r S (Y.A.edge ∘ w) X ∧
    ∀ X' : Fin (S.degree+1) → Plane, (∀ i, X' i ∈ Y.A.supports (w i)) →
      dist X' X < ρ S (Y.A.edge ∘ w) X

lemma Mesh.realizes (Y : Mesh P) {Z : Slab} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} (hw : w ∈ Y.surviving r Z S) :
    ∃ X : Fin (S.degree+1) → Plane, ∀ i, X i ∈ Y.A.supports (w i) := by
  classical
  have h := (Finset.mem_filter.mp hw).2.1
  unfold Mesh.nearTip at h
  push Not at h
  choose X hx _ using h
  exact ⟨X,hx⟩

lemma elapsed_pos (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) :
    0 < elapsed P S i := by
  unfold elapsed TimeSlot.instant
  split
  · exact P.pos
  · exact add_pos P.pos P.pos

lemma elapsed_sum (S : Window.Schedule (P.n+1)) :
    ∑ i, elapsed P S i = L := by
  unfold elapsed
  rw [S.duration_sum,Nat.cast_add,Nat.cast_one,add_mul,one_mul,P.duration]

open Shear
theorem Reference.alternatives (h₅ : 5 ≤ N) {m : ℕ} {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (hm : 3 ≤ m)
    {P : Subdivision hn hR (∑ j, B.length j)} (hr : 0 < r)
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane} (h : Reference P r S e X) :
    (∃ i, cornerTime 0 (e i) (X (previous i)) (X i) = elapsed P S i) ∨
    ((∃ w, timedChoice e X (elapsed P S) w) ∧
      ∀ w, timedChoice e X (elapsed P S) w → HasVariation (body hn hR 0) X w) :=
  h.2.flight_test h₅ B hm (elapsed_pos S) (elapsed_sum S) hr h.1

end Polygon.Transfer.NormalForm.Sectors
