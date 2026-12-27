import Polygon.OrbitSpatialExactPair

/-! # Longitudinal normal form for the physical sheet at its reference polygon -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

open Longitudinal

def translatedPhase (G : CornerPlan e T X) (u q : Longitudinal.Vector k) :=
  Beam.action (beams e T X) G.cutsᶜ 0 T G.image
    (G.leaveAt u ∘ previous) (G.arriveAt u) q

theorem Located.action_shift (H : G.Located R) :
    ∀ᶠ u : Longitudinal.Vector k in 𝓝 0, ∀ q, G.translatedPhase u q = Longitudinal.pair u q := by
  filter_upwards [H.length_shift] with u hu q
  unfold translatedPhase Beam.action Longitudinal.pair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply,hu]
  ring

theorem Located.common (H : G.Located R) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ q, G.translatedPhase (fun _ => t) q = 0 := by
  have hc : ContinuousAt (fun t : ℝ => (fun _ => t : Longitudinal.Vector k)) 0 := by fun_prop
  filter_upwards [hc.eventually (show ∀ᶠ u in 𝓝 ((fun t : ℝ => (fun _ => t : Longitudinal.Vector k)) 0),
    ∀ q, G.translatedPhase u q = Longitudinal.pair u q from H.action_shift)] with t ht q
  rw [ht]
  exact (left_kernel _).mpr (fun _ => rfl) _

theorem Located.on_sheet (H : G.Located R) (ha : ∀ i, G.entering i = G.leaving i) :
    ∀ᶠ u : Longitudinal.Vector k in 𝓝 0, ∀ q,
      Beam.action (beams e T X) G.cutsᶜ 0 T G.image
        (G.arriveAt u ∘ previous) (G.arriveAt u) q =
          ∑ i : Fin k, offsets k q i.succ * gaps k u i.succ := by
  filter_upwards [H.action_shift] with u hu q
  have he : G.leaveAt u = G.arriveAt u := by ext i; simp [leaveAt,arriveAt,ha]
  rw [← paired,← hu,translatedPhase,he]

end CornerPlan
open Longitudinal
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}

theorem Mesh.slotPhase_longitudinal
    (hl : l ∈ CornerPlan.sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (CornerPlan.plan _ _ _ hl).Located R)
    (hv : ¬(CornerPlan.plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts) :
    let A := CornerPlan.plan _ _ _ hl
    ∀ᶠ u : Longitudinal.Vector S.degree in 𝓝 0, ∀ q,
      Y.slotPhase S w V (CornerPlan.directSet (Y.A.edge ∘ w) (elapsed P S) V) l 0
        (A.arriveAt u,q) =
        ∑ i : Fin S.degree, offsets S.degree q i.succ * gaps S.degree u i.succ := by
  intro A
  have he : A.cutsᶜ = CornerPlan.directSet (Y.A.edge ∘ w) (elapsed P S) V := compl_compl _
  have hh := H.on_sheet (fun i => H.align hv (hi i))
  unfold Mesh.slotPhase
  rw [← he]
  exact hh

end Polygon.Transfer.NormalForm.Sectors
