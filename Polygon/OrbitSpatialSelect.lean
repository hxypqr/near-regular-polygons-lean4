import Polygon.OrbitSpatialScreen
import Polygon.OrbitSpatialSupport

/-! # Select space-time meshes with uniformly isolated visits to vertices -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}

theorem Subdivision.clear_localize (h₅ : 5 ≤ N) (P : Subdivision hn hR L)
    (ht : P.t ∉ tipTimes N) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ι : Type}
      (U : (Fin (P.n+1) → Fin N) → ι → Set (Fin (P.n+1) → Plane)),
      (∀ e i, IsOpen (U e i)) →
      (∀ e x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance P.t x →
        Flights e P.t x → ∃ j, x ∈ U e j) → ∀ {η : ℝ}, 0 < η →
      ∃ Y : Mesh P, Y.ε < η ∧ P.t-Y.ε < Y.W.lo ∧ Y.W.hi < P.t+Y.ε ∧ Y.ClearMesh r ∧
        ∀ w ∈ Y.retained, ∃ j, ∀ x : Fin (P.n+1) → Plane,
          (∀ i, x i ∈ Y.A.supports (w i)) → x ∈ U (Y.A.edge ∘ w) j := by
  obtain ⟨r,hr,he⟩ := clear_flights (n:=P.n) ht
  refine ⟨r,hr,?_⟩
  intro ι U ho hc η hη
  let V := fun e i => U e i ∩ {x | Clear N r x}
  have hu e (x : Fin (P.n+1) → Plane) (hx : ∀ i, x i ∈ (body hn hR 0).pts) (hw : Walk advance P.t x)
      (hf : Flights e P.t x) : ∃ j, x ∈ V e j := by
    obtain ⟨j,hj⟩ := hc e x hx hw hf
    exact ⟨j,hj,he e x hf⟩
  obtain ⟨Y,hY,hd,hh,hy⟩ := P.localize_flights h₅ V
    (fun e i => (ho e i).inter (clear_open N r)) hu hη
  refine ⟨Y,hY,hd,hh,?_,?_⟩
  · intro w hw x hx
    obtain ⟨j,hj⟩ := hy w hw
    exact (hj x hx).2
  · intro w hw
    obtain ⟨j,hj⟩ := hy w hw
    exact ⟨j,fun x hx => (hj x hx).1⟩

theorem clear_meshes (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ η : ℝ, 0 < η → ∃ Y : Mesh P, Y.ε < η ∧ P.t-Y.ε < Y.W.lo ∧
        Y.W.hi < P.t+Y.ε ∧ Y.ClearMesh r := by
  obtain ⟨P,hp,ht⟩ := split_tips h₅ hn hR hL hδ
  obtain ⟨r,hr,he⟩ := P.clear_localize h₅ ht
  refine ⟨P,hp,r,hr,fun η hη => ?_⟩
  obtain ⟨Y,hY,hl,hh,hc,_⟩ := he (fun _ (_ : Unit) => univ)
    (fun _ _ => isOpen_univ) (fun _ _ _ _ _ => ⟨(),mem_univ _⟩) hη
  exact ⟨Y,hY,hl,hh,hc⟩

end Polygon.Transfer.NormalForm.Sectors
