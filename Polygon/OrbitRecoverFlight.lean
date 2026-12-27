import Polygon.OrbitStageHex
import Polygon.OrbitRecoverMarked
import Polygon.OrbitRecoverSpelling

/-! # A point in a developed copy determines its actual time on a recorded path -/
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
variable {p q x y v : Plane} {a b c s t : ℝ} {f g : ℝ → Plane}
    {u l : List (Fin n)} (H : Arena (0 : space n) R)

include H in
lemma active_on_boundary (hp : p ∈ frontier R.pts) : ∃ i, face (0:space n) i p = 1 := by
  have hh := hp.2
  rw [H.strict] at hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,le_antisymm ((H.inside p).mp (R.compact.isClosed.closure_eq ▸ hp.1) i) hi⟩

include H in
lemma time_on_flight (hp : p ∈ frontier R.pts) (hf : Ray.Flight R p v t)
    (hx : line p v s ∈ R.pts) : s ∈ Icc 0 t := by
  have hhalf := hf.inside (t/2) ⟨half_pos hf.pos,half_lt_self hf.pos⟩
  constructor
  · obtain ⟨i,hi⟩ := active_on_boundary H hp
    have ha := (H.strict _).mp hhalf i
    have hb := (H.inside _).mp hx i
    rw [line,map_add,map_smul,smul_eq_mul,hi] at ha hb
    have hv : face 0 i v < 0 := neg_of_mul_neg_right (by linarith : t/2 * face 0 i v < 0)
      (half_pos hf.pos).le
    by_contra! hh
    linarith [mul_pos_of_neg_of_neg hh hv]
  obtain ⟨i,hi⟩ := active_on_boundary H hf.ends
  have ha := (H.strict _).mp hhalf i
  have hb := (H.inside _).mp hx i
  rw [line,map_add,map_smul,smul_eq_mul] at ha hb hi
  have hv : 0 < face 0 i v := pos_of_mul_pos_right (by linarith : t/2 * face 0 i v > 0)
    (half_pos hf.pos).le
  by_contra! hh
  linarith [mul_lt_mul_of_pos_right hh hv]

lemma Recorded.duration (hf : Recorded R q u p v t f) : 0 < t := by
  induction u generalizing p v t f with
  | nil => exact hf.1.pos
  | cons i w ih =>
    obtain ⟨a,g,ha,_,hg,_⟩ := hf
    linarith [ih hg,ha.pos]

lemma Recorded.at_zero (hf : Recorded R q u p v t f) : f 0 = p := by
  cases u with
  | nil => rw [hf.2.2];simp [line]
  | cons i w =>
    obtain ⟨a,g,ha,_,_,rfl⟩ := hf
    rw [glue,if_pos ha.pos.le];simp [line]

include H in
theorem Recorded.through (hp : p ∈ frontier R.pts) (hf : Recorded R q (u++l) p v t f)
    (hx : x ∈ R.pts) (he : Path.iso 0 u x = line p v s) :
    s ∈ Icc 0 t ∧ f s = x := by
  induction u generalizing p v t f s with
  | nil =>
    change x = line p v s at he
    subst x
    cases l with
    | nil => exact ⟨time_on_flight H hp hf.1 hx,by rw [hf.2.2]⟩
    | cons i l =>
      obtain ⟨a,g,ha,_,hg,rfl⟩ := hf
      have ht := time_on_flight H hp ha hx
      exact ⟨⟨ht.1,by linarith [ht.2,hg.duration]⟩,if_pos ht.2⟩
  | cons i u ih =>
    obtain ⟨a,g,ha,hi,hg,rfl⟩ := hf
    have he' : Path.iso 0 u x = line (line p v a) (reflect 0 i v) (s-a) := by
      rw [←reflect_shift 0 hi,←he]
      exact (bounce_twice _ _ _).symm
    obtain ⟨⟨hs,hu⟩,hh⟩ := ih (H.edge_mem hi) hg he'
    exact ⟨⟨by linarith [ha.pos],by linarith⟩,
      (HexCurve.glue_right hg.at_zero.symm (by linarith : a ≤ s)).trans hh⟩

end FamilyCurve
end Polygon.Transfer.NormalForm.Sectors
