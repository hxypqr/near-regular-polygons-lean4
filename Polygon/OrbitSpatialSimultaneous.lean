import Polygon.OrbitSpatialSlotLocal
import Polygon.OrbitSpatialFinite
import Polygon.OrbitSpatialDoubleMesh

/-! # A single space-time mesh for every possible schedule of the same total length -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}


def elapsed (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) :=
  (S.label i).instant P.t

open scoped Classical in
def Mesh.surviving (Y : Mesh P) (r : ℝ) (Z : Slab) (S : Window.Schedule (P.n+1)) :=
  Finset.univ.filter fun w : Y.SlotWord S => (∀ i, ¬ Y.nearTip r (w i)) ∧ ¬ Y.slotMiss Z S w

def localizedCover (Y : Mesh P) (r : ℝ) (Z : Slab)
    (J : Window.Schedule (P.n+1) → Type)
    (U : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) → J S →
      Set (Fin (S.degree+1) → Plane)) :=
  ∀ S, ∀ w ∈ Y.surviving r Z S, ∃ j, ∀ X : Fin (S.degree+1) → Plane,
    (∀ i, X i ∈ Y.A.supports (w i)) → X ∈ U S (Y.A.edge ∘ w) j

theorem simultaneous_meshes (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (J : Window.Schedule (P.n+1) → Type)
        (U : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin N) →
          J S → Set (Fin (S.degree+1) → Plane)),
        (∀ S e j, IsOpen (U S e j)) →
        (∀ (S : Window.Schedule (P.n+1)) e (x : Fin (S.degree+1) → Plane), (∀ i, x i ∈ outerRegion N (body hn hR 0) r) →
          TimedFlights e (elapsed P S) x → ∃ j, x ∈ U S e j) →
        ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab), 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧
          Y.ClearMesh r ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
          localizedCover Y r Z J U := by
  classical
  obtain ⟨P,hp,r,hr,he⟩ := double_meshes h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro J U ho hc η hη
  have hb := (eventually_all.mpr fun S => timed_cover h₅ (normal_data hn hR).self_of_nhds
    r (elapsed P S) (U S) (ho S) (hc S)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨a,ha,hl,hu⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and hb)).exists
  obtain ⟨Y,Z,hε,hY,hc,hZ,hp',h₁,h₂,h₃,h₄⟩ := he a ha
  have hsmall : Y.ShortPair Z a := ⟨hY,h₁,h₂,h₃,h₄⟩
  refine ⟨Y,Z,hε,⟨hY.trans hl,by linarith,by linarith,by linarith,by linarith⟩,hc,hZ,hp',?_⟩
  intro S w hw
  obtain ⟨hf,hm⟩ := (Finset.mem_filter.mp hw).2
  rcases hu S (Y.A.c ∘ w) (fun i => Y.away_center hε (hf i)) (Y.A.edge ∘ w) with hj|h
  · obtain ⟨j,hj⟩ := hj
    refine ⟨j,fun X hx => hj (Metric.mem_closedBall.mpr ((dist_pi_le_iff ha.le).mpr ?_))⟩
    exact fun i => (Metric.mem_closedBall.mp (Y.fine.support _ (hx i))).trans hY.le
  exact (hm (Y.exclude_slot hsmall w h)).elim

end Polygon.Transfer.NormalForm.Sectors
