import Polygon.OrbitSpatialMixedSum
import Polygon.OrbitSpatialMixedAccuracy
import Polygon.OrbitSpatialCornerTrace

/-! # Select a reference plan for every term of the through-tip sum -/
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

open CornerPlan
open scoped Classical

variable {η : ℝ} {ρ σ : Accuracy P}


abbrev Anchors (Y : Mesh P) :=
  ∀ S : Window.Schedule (P.n+1), Y.SlotWord S → Fin (S.degree+1) → Plane

def Placed (Y : Mesh P) (r : ℝ) (Z : Slab) (σ : Accuracy P) (η : ℝ) (U : Y.Anchors) :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S,
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    Reference P r S e X ∧ (directSet e T X)ᶜ.Nonempty ∧
      η < σ S e X ∧ Y.Centered S w X (σ S e X) ∧
      ∀ a, ∀ ha : a ∈ sheets e T X, (CornerPlan.plan e T X ha).Located R

theorem place_tips (h₅ : 5 ≤ N) (hr : 0 < r) (ha : RefinesMixed P r ρ σ)
    (hs : Y.ShortPair Z η) (he : η < P.radius/2) :
    ∃ U, Y.Placed r Z σ η U := by
  unfold Placed
  have hh (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
      ∃ X, w ∈ Y.tipSlots r Z σ η S →
        let e := Y.A.edge ∘ w
        let T := elapsed P S
        Reference P r S e X ∧ (directSet e T X)ᶜ.Nonempty ∧
          η < σ S e X ∧ Y.Centered S w X (σ S e X) ∧
          ∀ a, ∀ h : a ∈ sheets e T X, (CornerPlan.plan e T X h).Located R := by
    by_cases hw : w ∈ Y.tipSlots r Z σ η S
    · obtain ⟨hw',ht⟩ := Finset.mem_filter.mp hw
      have hσ : ∀ e x, Reference P r S e x → σ S e x + Y.ε ≤ P.radius := by
        intro e x hx
        linarith [(ha S e x hx).2.2.1,hs.1]
      obtain ⟨V,hV⟩ := MeetsTip.plans h₅ hr ht hw' hσ
      exact ⟨V,fun _ => hV⟩
    exact ⟨0,fun h => (hw h).elim⟩
  choose U hu using hh
  exact ⟨U,hu⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors

