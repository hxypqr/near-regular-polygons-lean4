import Polygon.OrbitRecoverFlight
import Polygon.OrbitUniqueSpan

/-! # Physical time at a marked sample on an unfolded arm -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical Fin.CommRing
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}
open Shear Shear.Billiard Ray
open HexCurve (glue)

namespace FamilyCurve
variable {x y v : Plane} {a b c s t : ℝ} {f : ℝ → Plane}
    {u l : List (Fin n)} {M : Leg n}

theorem Along.through (hf : Along R M f) (hn : 3 ≤ n) (hR : Regular n R)
    (hx : x ∈ R.pts) (hm : M.word = u++l)
    (he : Path.iso 0 u x = line (tip M.start) (outgoing M) (s/M.length 0)) :
    s ∈ Icc 0 (M.length 0) ∧ f s = x := by
  obtain ⟨g,hg,rfl⟩ := hf
  rw [hm] at hg
  have h := regular hn hR
  obtain ⟨⟨hs,ht⟩,hx'⟩ := Recorded.through h (h.vertex_frontier _) hg hx he
  have hp : 0 < M.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr M.nonzero)
  exact ⟨⟨by simpa only [zero_mul] using (le_div_iff₀ hp).mp hs,(div_le_one hp).mp ht⟩,hx'⟩

theorem Along.reduced (hf : Along R M f) (hn : 3 ≤ n) (hR : Regular n R)
    (h₁ : Contacts 0 (tip M.start) x u s) (h₂ : Contacts 0 x (tip M.finish) l t)
    (he : M.length 0 = s+t)
    (ht : Path.iso 0 (u++l) (tip M.finish) - tip M.start = outgoing M) :
    ∃ u' l', M.word = u'++l' ∧ Path.iso 0 u' x = Path.iso 0 u x := by
  have hd : dist (tip M.start) (Path.iso 0 (u++l) (tip M.finish)) = s+t := by
    rw [dist_comm,dist_eq_norm,ht,←he]
    rfl
  obtain ⟨u',l',h₁',h₂',hs,hev,hx⟩ := Contacts.split_reduce h₁ h₂ hd
  refine ⟨u',l',Contacts.physical_word (regular hn hR) (hf.trajectory hn hR)
    (h₁'.append h₂') hs ?_ ?_,hx⟩
  · rw [hev]; exact hd
  · rw [hev]; exact ht

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
