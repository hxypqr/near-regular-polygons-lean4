import Polygon.OrbitSpatialLocalization
import Polygon.OrbitRouteStrictTrace

/-! # The number of corner visits is independent of the reflected image tuple -/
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

def ActiveSlot (Y : Mesh P) (U : Y.Anchors) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) := (Y.stationarySheets S w (U S w)).Nonempty

def anchorCuts (Y : Mesh P) (U : Y.Anchors) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) := (directSet (Y.A.edge ∘ w) (elapsed P S) (U S w))ᶜ

theorem stationary_options (H : ShieldedTerms Y r Z σ η U M)
    (hw : w ∈ Y.tipSlots r Z σ η S) (hl : l ∈ Y.stationarySheets S w (U S w)) :
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ ha : l ∈ sheets e T X, let G := CornerPlan.plan e T X ha
      G.Located R ∧ ¬G.Varies R ∧ (∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) ∧
      ((∃ A ⊆ G.cuts, A.card = m+1 ∧ ∀ i ∈ A, Y.Shielded Z S w i) ∨
        G.Leading R M ∧ ∀ i ∈ G.cuts, Y.Shielded Z S w i) := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hl
  obtain ⟨hh,hd,hv⟩ := retained_options H hw ha
  exact ⟨hh,hd,Or.resolve_left hv (hb hh)⟩

theorem active_excess (H : ShieldedTerms Y r Z σ η U M)
    (hw : w ∈ Y.tipSlots r Z σ η S) (ha : Y.ActiveSlot U S w)
    (hne : (Y.anchorCuts U S w).card ≠ m) :
    ∃ A ⊆ Y.anchorCuts U S w, A.card = m+1 ∧ (∀ i ∈ A, Y.Shielded Z S w i) ∧
      ∀ i ∈ A, i+1 ∉ A ∧ i-1 ∉ A := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨_,_,_,hs,hp⟩ := stationary_options H hw hl
  rcases hp with ⟨A,hA,hc,ht⟩ | ⟨⟨_,hc,_⟩,_⟩
  · exact ⟨A,hA,hc,ht,fun i hi => ⟨fun h => (hs i (hA hi)).1 (hA h),
      fun h => (hs i (hA hi)).2 (hA h)⟩⟩
  exact (hne hc).elim

theorem active_leading (H : ShieldedTerms Y r Z σ η U M)
    (hw : w ∈ Y.tipSlots r Z σ η S) (hl : l ∈ Y.stationarySheets S w (U S w))
    (heq : (Y.anchorCuts U S w).card = m) :
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ ha : l ∈ sheets e T X, let G := CornerPlan.plan e T X ha
      G.Located R ∧ ¬G.Varies R ∧ (∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts) ∧
      G.Leading R M ∧ ∀ i ∈ G.cuts, Y.Shielded Z S w i := by
  obtain ⟨ha,hd,hv,hs,hp⟩ := stationary_options H hw hl
  refine ⟨ha,hd,hv,hs,hp.resolve_left ?_⟩
  rintro ⟨A,hA,hc,_⟩
  have : m+1 ≤ m := hc ▸ (Finset.card_le_card hA).trans_eq heq
  omega

end Mesh
end Polygon.Transfer.NormalForm.Sectors
