import Polygon.OrbitSpatialDirectAccuracy
import Polygon.OrbitSpatialSignedInner

/-! # Dichotomy for every surviving slot with a single space-time tolerance -/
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

open Cone.Slab.Slice
open scoped ContDiff

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {x : space N} {s d : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


lemma InBand.mono {η : ℝ} (h : InBand C D η) (hle : η ≤ d) : InBand C D d :=
  fun a x hx => (h a x hx).trans_le hle

lemma ShortPair.narrow {η : ℝ} (hs : Y.ShortPair Z η) (hle : η ≤ d)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (V : Fin (S.degree+1) → Plane) :
    Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) V) d (Y.slotApertures Z S) := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hs
  intro i
  by_cases he : (S.label i).width = 1
  · simp only [beams,slotApertures,elapsed,TimeSlot.instant,TimeSlot.aperture,he,if_true]
    constructor <;> linarith
  simp only [beams,slotApertures,elapsed,TimeSlot.instant,TimeSlot.aperture,if_neg he]
  constructor <;> linarith

def MeetsTip (Y : Mesh P) (r : ℝ) (ρ : Accuracy P) (η : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  ∃ V, Reference P r S (Y.A.edge ∘ w) V ∧
    (∃ i, cornerTime 0 (Y.A.edge (w i)) (V (previous i)) (V i) = elapsed P S i) ∧
    η < ρ S (Y.A.edge ∘ w) V ∧ ∀ X : Fin (S.degree+1) → Plane,
      (∀ i, X i ∈ Y.A.supports (w i)) → dist X V < ρ S (Y.A.edge ∘ w) V

def DirectSlot (Y : Mesh P) (Z : Slab) (C D : Cutoff) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) :=
  ∃ (V : Fin (S.degree+1) → Plane) (d : ℝ), 0 < d ∧ Y.Centered S w V d ∧
    InBand C D d ∧ DirectControl hn hR (Y.A.edge ∘ w) (elapsed P S) V d ∧
    Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) V) d (Y.slotApertures Z S)

theorem slot_dichotomy {ρ σ : Accuracy P} {η : ℝ}
    (hη : 0 < η) (hs : Y.ShortPair Z η) (hb : InBand C D η)
    (hf : FitsDirect P r σ) (hl : ∀ S e X, Reference P r S e X → σ S e X < ρ S e X)
    (hr : Resolved Y r Z σ η) (hw : w ∈ Y.surviving r Z S) :
    Y.MeetsTip r ρ η S w ∨ Y.DirectSlot Z C D S w := by
  obtain ⟨v,hv,hd,ht⟩ := hr S w hw
  by_cases hh : DirectArrival (Y.A.edge ∘ w) (elapsed P S) v
  · exact .inr ⟨v,_,hη.trans hd,fun X hX => mem_closedBall.mpr (ht X hX).le,
      hb.mono hd.le,hf S _ v hv hh,hs.narrow hd.le S w v⟩
  unfold DirectArrival at hh
  push Not at hh
  have he := hl _ _ _ hv
  exact .inl ⟨v,hv,hh,hd.trans he,fun X hX => (ht X hX).trans he⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors

