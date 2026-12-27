import Polygon.OrbitWordParamConeApexSheets
import Polygon.OrbitSpatialClear
import Polygon.OrbitSpatialLocalize

/-! # Localization to six explicit travel times in every sector -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}

theorem screen_of_tip {δ : ℝ} {x y : Plane} (hd : δ ∈ Ioo (0:ℝ) π)
    (hz : x = 0 ∨ y = 0) (ht : ‖x‖ + ‖y‖ ≠ t) :
    Screen δ x y t := by
  obtain ⟨ρ,hρ,U,_,hh,h⟩ := Slab.apex_sheets hd hz ht
  exact ⟨ρ,hρ,U,hh,h⟩

theorem flight_screen (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (i : Fin N) {x y : Plane} (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (H : ¬ Flight i x y t) :
    Screen (Tail.Fan.delta (0:space N) i) (centerFrame 0 i x) (centerFrame 0 i y) t := by
  by_cases hz : centerFrame 0 i x = 0 ∨ centerFrame 0 i y = 0
  · refine screen_of_tip (G.gap i) hz ?_
    rw [point_lens,point_lens]
    exact fun h => H (Or.inl h)
  refine screen_away h₅ G hx hy ?_
  rintro (rfl|rfl|he)
  · exact hz (.inl (norm_eq_zero.mp (by rw [point_lens,dist_self])))
  · exact hz (.inr (norm_eq_zero.mp (by rw [point_lens,dist_self])))
  exact H he

theorem not_flights {e : Fin (n+1) → Fin N} {x : Fin (n+1) → Plane}
    (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N)) (hx : ∀ i, x i ∈ K.pts)
    (hc : ¬ Flights e t x) :
    ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), Exclude e t w.1 w.2 := by
  unfold Flights at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨ρ,hρ,U,he,hh⟩ := flight_screen h₅ G _ (hx _) (hx _) hi
  obtain ⟨d,hd,h⟩ := Slab.moving_frame (by omega) (e i)
    (x:=x (previous i)) (y:=x i) he
  exact exclude_of_box i hρ hd U hh h

theorem Subdivision.localize_flights (h₅ : 5 ≤ N) (P : Subdivision hn hR L) {ι : Type}
    (U : (Fin (P.n+1) → Fin N) → ι → Set (Fin (P.n+1) → Plane))
    (ho : ∀ e i, IsOpen (U e i))
    (hc : ∀ e x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance P.t x →
      Flights e P.t x → ∃ j, x ∈ U e j) {η : ℝ} (hη : 0 < η) :
    ∃ Y : Mesh P, Y.ε < η ∧ P.t-Y.ε < Y.W.lo ∧ Y.W.hi < P.t+Y.ε ∧
      ∀ w ∈ Y.retained, ∃ j, ∀ x : Fin (P.n+1) → Plane,
        (∀ i, x i ∈ Y.A.supports (w i)) → x ∈ U (Y.A.edge ∘ w) j := by
  exact P.localize_of_exclusion (Flights · P.t ·)
    (fun _ _ hx _ h => not_flights h₅ (normal_data hn hR).self_of_nhds hx h)
    U ho hc hη

end Polygon.Transfer.NormalForm.Sectors
