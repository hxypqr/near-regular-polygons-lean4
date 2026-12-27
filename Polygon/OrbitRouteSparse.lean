import Polygon.OrbitRouteTipChoices

/-! # Stationary tip fronts cannot occupy consecutive short slots

The separation is a travel bound, so it includes the repeated-tip
case. A radial return to the same tip would also have to be a
genuine positive-length leg of the polygon. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard
open Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X}

theorem adjacent_cost (h₅ : 5 ≤ n) (hK : Regular n K) (h : C.Located K)
    (hv : ¬C.Varies K) {i : Fin (k+1)} (hi : i ∈ C.cuts) (hj : i+1 ∈ C.cuts) :
    3/4 ≤ T i + T (i+1) := by
  have hs : 3 ≤ n := by omega
  have H := (near_tables h₅ hK).self_of_nhds
  have G := (Tail.Fan.normal_data hs hK).self_of_nhds
  rw [regular_zero _ hK] at H G
  have hh := C.critical hv i
  rw [before,after,if_pos hi,if_pos hj] at hh
  have a := ContactArc.free K (0:space n) (h.off i (e i+1)).symm
  have b := ContactArc.free K (0:space n) (h.off i (e (i+1)+1))
  have hab := a.join b (h.inside i) (h.off i) hh
  obtain ⟨M,_,_,_,he,hm,_⟩ := hab.physical H.toArena G
  have hl := (H.passage_minimum hm).trans_eq he
  rw [←C.corner _ hi,←C.corner _ hj,cornerTime,cornerTime,previous_sub (i+1),add_sub_cancel_right]
  unfold tip at hl
  rw [dist_comm (point (e (i+1)+1) 0)] at hl
  linarith [dist_nonneg (x:=X (previous i)) (y:=point (e i+1) 0),
    dist_nonneg (x:=X (i+1)) (y:=point (e (i+1)+1) 0)]

theorem sparse (h₅ : 5 ≤ n) (hK : Regular n K) (h : C.Located K)
    (hv : ¬C.Varies K) (ht : ∀ i, T i < 3/8) {i : Fin (k+1)} (hi : i ∈ C.cuts) :
    i+1 ∉ C.cuts ∧ i-1 ∉ C.cuts := by
  constructor
  · intro hj
    linarith [adjacent_cost h₅ hK h hv hi hj,ht i,ht (i+1)]
  intro hj
  have he := adjacent_cost h₅ hK h hv hj (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at he
  linarith [ht i,ht (i-1)]

theorem sparse_elapsed (h₅ : 5 ≤ n) {L : ℝ} {P : Subdivision hn hK L}
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin n}
    {X : Fin (S.degree+1) → Plane} {D : CornerPlan e (elapsed P S) X}
    (h : D.Located K) (hv : ¬D.Varies K) (ht : P.t+P.t < 3/8)
    {i : Fin (S.degree+1)} (hi : i ∈ D.cuts) :
    i+1 ∉ D.cuts ∧ i-1 ∉ D.cuts := by
  refine sparse h₅ hK h hv (fun j => ?_) hi
  unfold elapsed TimeSlot.instant
  split <;> linarith [P.pos]

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
