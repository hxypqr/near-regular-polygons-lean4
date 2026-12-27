import Polygon.OrbitRouteRadialDomain
import Polygon.BridgeChord

/-! Two consecutive short corner legs in a mixed branch necessarily
turn about the very same moving vertex. No stationarity hypothesis is used. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open OrbitMark OrbitFactor Set Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {X : Fin (k+1) → Plane}
    {i : Fin (k+1)}

omit [NeZero n] in
lemma short_tip_injective (hn : 3 ≤ n) {a b : Fin n} (h : dist (tip a) (tip b) < 1) :
    a = b := by
  simp only [tip,point,map_zero,add_zero] at h
  by_contra hne
  have hs : dist (vertex n a) (vertex n b)^2 < 1 := by
    nlinarith [dist_nonneg (x:=vertex n a) (y:=vertex n b)]
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hne (Fin.ext h)) with ha|ha
  · exact hs.not_ge (Chord.single hn ha)
  rw [dist_comm] at hs
  exact hs.not_ge (Chord.single hn ha)

theorem adjacent_same (F : CornerPlan e T X) (hn : 3 ≤ n) (hi : i ∈ F.cuts)
    (hj : i+1 ∈ F.cuts) (ht : T i + T (i+1) < 1) :
    e i = e (i+1) := by
  refine add_right_cancel (show e i+1 = e (i+1)+1 from short_tip_injective hn ?_)
  refine (dist_triangle _ (X i) _).trans_lt ?_
  rw [← F.corner _ hi,← F.corner _ hj,cornerTime,cornerTime,previous_sub (i+1),
    add_sub_cancel_right] at ht
  rw [dist_comm (tip _)]
  unfold tip
  linarith [dist_nonneg (x:=X (previous i)) (y:=point (e i+1) 0),
    dist_nonneg (x:=X (i+1)) (y:=point (e (i+1)+1) 0)]

theorem adjacent_elapsed {L : ℝ} {P : Subdivision hn hK L}
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin n}
    {X : Fin (S.degree+1) → Plane} (F : CornerPlan e (elapsed P S) X)
    (ht : P.t+P.t < 1/2) {i : Fin (S.degree+1)}
    (hi : i ∈ F.cuts) (hj : i+1 ∈ F.cuts) : e i = e (i+1) := by
  apply F.adjacent_same hn hi hj
  have he (j : Fin (S.degree+1)) : elapsed P S j < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  linarith [he i,he (i+1)]

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

