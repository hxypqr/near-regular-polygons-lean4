import Polygon.OrbitActualTheorem
import Polygon.OrbitSeamLocal

/-! # The actual short-time windows disappear on the joined stationary axis

The statements allow simultaneous ordinary side cuts. Incoming and outgoing
evaluations use the two representations of the same sample. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing

namespace CornerPlan
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {i : Fin (k+1)} {u : ℝ}

lemma Located.elapsed_tip (H : G.Located R) (hu : G.Spaced (fun _ => u))
    (hi : i ∈ G.cuts) :
    cornerTime 0 (e i) (G.leaveAt (fun _ => u) (previous i)) (G.arriveAt (fun _ => u) i) =
      T i := by
  have hp : previous i+1 = i := by rw [previous_sub,sub_add_cancel]
  obtain ⟨ha,hb⟩ := (hu i).1 hi
  let q := point (e i+1) (0:space n)
  have hd := radial_leave (X (previous i)) q (H.off _ _) u ha.le
  have hf := radial_enter (X i) q (H.off _ _) u hb.le
  simp only [cornerTime,leaveAt,arriveAt,leaving,entering,after,before,hp,if_pos hi,tip]
  rw [hd,hf,← G.corner i hi,cornerTime]
  dsimp only [q]
  ring

lemma Located.elapsed_direct (H : G.Located R) (hu : G.Spaced (fun _ => u))
    (hi : i ∉ G.cuts) :
    trail (e i) 0 (G.leaveAt (fun _ => u) (previous i)) (G.arriveAt (fun _ => u) i)
      (G.image i).1 (G.image i).2 = T i := by
  have hd := H.direct_time i hi
  have hp : previous i+1 = i := by rw [previous_sub,sub_add_cancel]
  have hx := H.ne_after (previous i)
  rw [after,hp,if_neg hi] at hx
  have he : trail (e i) 0 (G.leaveAt (fun _ => u) (previous i)) (G.arriveAt (fun _ => u) i)
      (G.image i).1 (G.image i).2 = straightGap T (fun _ => u) i := by
    rw [leaveAt,arriveAt,leaving,entering,after,before,hp,if_neg hi,if_neg hi,straightGap,←hd]
    exact direct_shift 0 _ _ _ hx _ _ (by rw [hd]; exact ((hu i).2 hi).le)
  simpa only [straightGap,add_sub_cancel_right] using he

end CornerPlan

namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}

lemma aperture_captures (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) :
    (Y.slotApertures Z S i).Captures (elapsed P S i) := by
  unfold slotApertures elapsed TimeSlot.instant TimeSlot.aperture
  split
  · exact Y.confined.captures
  · exact hz.captures

lemma aperture_value (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) :
    (Y.slotApertures Z S i).strip (elapsed P S i) = 1 ∧
    (Y.slotApertures Z S i).windowWeight (elapsed P S i) = 1 := by
  have h := aperture_captures hz S i
  exact ⟨((strip_inside _ ⟨h.low,h.high.le⟩).trans h.plateau).self_of_nhds,
    ((window_inside _ ⟨h.low,h.high⟩).trans h.plateau).self_of_nhds⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
