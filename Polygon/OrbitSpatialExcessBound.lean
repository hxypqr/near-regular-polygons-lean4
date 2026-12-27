import Polygon.OrbitSpatialSelectedTrace
import Polygon.OrbitSpatialAngularSeparation

/-! # Reduction of higher orders to two Hilbert–Schmidt passages and bounded chains -/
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


namespace Mesh
open scoped Classical

variable {w : Y.SlotWord S} {U : Y.Anchors} {ρ : Accuracy P}


variable {M : CircuitFamily N m j}

def ExcessBounds (Y : Mesh P) (m : ℕ) (r : ℝ) (Z : Slab) (σ : Accuracy P)
    (η : ℝ) (U : Y.Anchors) (C D : Cutoff) (x : space N) : Prop :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
    ∀ A ⊆ Y.anchorCuts U S w, A.card = m+1 →
      (∀ i ∈ A, Y.Shielded Z S w i) → (∀ i ∈ A, i+1 ∉ A ∧ i-1 ∉ A) →
      Y.AngularSeparation m Z C D x S w A

def leadingValue (Y : Mesh P) (m : ℕ) (U : Y.Anchors) (Z : Slab) (C D : Cutoff)
    (x : space N) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (h s : ℝ) :=
  if (Y.anchorCuts U S w).card = m then Y.stationarySum Z C D x S w (U S w) h s else 0

theorem excess_rate (hv : ShieldedTerms Y r Z σ η U M) (hw : w ∈ Y.tipSlots r Z σ η S)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc₀ : Away C) (hd₀ : Away D)
    (x : space N) (hb : Y.ExcessBounds m r Z σ η U C D x) :
    Rate (target m) (fun h s => Y.selectedValue m U Z C D x S w h s -
      Y.leadingValue m U Z C D x S w h s) := by
  by_cases hc : (Y.anchorCuts U S w).card = m
  · exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [selectedValue,leadingValue,hc]⟩
  by_cases ha : Y.ActiveSlot U S w
  · obtain ⟨A,hA,hn,hs,hd⟩ := active_excess hv hw ha hc
    simpa only [selectedValue,leadingValue,if_neg hc,if_pos ha,sub_zero] using
      ((hb S w hw ha A hA hn hs hd).truncate hs hz hc₀ hd₀).rate hz hc₀ hd₀
  exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [selectedValue,leadingValue,hc,ha]⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
