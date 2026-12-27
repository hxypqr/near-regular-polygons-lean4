import Polygon.OrbitRouteCornerLegal
import Polygon.OrbitSpatialClassified

/-! # True interior radial charts and their measured diffraction weights -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab CornerRate Tail.Fan CutOrder Hexagon.Packet.Spectral
variable {n k m l : ℕ} [NeZero n] [NeZero m] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X} {B : CircuitFamily n m l}

theorem at_open_center {i : Fin n} {p : Plane} (H : NearTable (0:space n) K)
    (G : Tail.Fan.NormalData K (0:space n))
    (hp : dist p (tip (i+1)) < 3/4)
    (ha : centerFrame 0 i p ∈ Sector.cone (Tail.Fan.delta 0 i)) :
    p ∈ interior K.pts := by
  apply (H.radial_iff hp).mpr
  simp only [Billiard.face,line_face G,div_lt_one (G.positive _)]
  have he : Tangential.face (theta 0 i) (point (i+1) 0) = CornerRate.support K.pts (theta 0 i) := (G.ends i).2
  have he' : Tangential.face (theta 0 (i+1)) (point (i+1) 0) = CornerRate.support K.pts (theta 0 (i+1)) := (G.ends (i+1)).1
  simpa only [Sector.cone,mem_inter_iff,mem_setOf_eq,centerFrame,Region.polarFrame,
    Region.face_frame,add_zero,G.order.forward,G.next,map_sub,he,he',sub_neg] using ha

namespace CornerPlan

def flux (hc : C.cuts.card = m) (w : Fin m → List (Fin n)) :=
  (-1:ℝ)^(∑ i, (w i).length) * ∏ i,
    let j := atSlot hc i
    let F := fun b => leading (readings (e j) (X (previous j)) (X j) 0 b).1
    (F false - F true) / √(length hc i)

theorem measured {hc : C.cuts.card = m} {w : Fin m → List (Fin n)}
    {D : Circuit n m}
    (he : ∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) (D.legs i))
    (hf : ∀ i, StrictFront (e (atSlot hc i)) (X (previous (atSlot hc i))) (X (atSlot hc i))
        (alpha D.legs i) (betaRay D.legs i)) :
    D.W = flux hc w := by
  have hs : (-1:ℝ)^D.hits = (-1:ℝ)^(∑ i, (w i).length) := by
    rw [Circuit.hits,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => (he i).sign
  rw [Circuit.W,flux,hs]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    dsimp only
    rw [(hf i).coefficient false,(hf i).coefficient true,(he i).time]
    rfl

theorem Matches.physical (h₅ : 5 ≤ n) (hK : Regular n K) (h : C.Located K) (hm : C.Matches B) :
    ∃ (hc : C.cuts.card = m) (w : Fin m → List (Fin n)) (a : Fin l),
      (∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) ((B.circuits a).legs i)) ∧
      B.length a = ArmRecord.phaseLength (label hc) w ∧
      B.first a = ArmRecord.first (label hc) w ∧ B.W a = flux hc w ∧
      ∀ i, StrictFront (e (atSlot hc i)) (X (previous (atSlot hc i))) (X (atSlot hc i))
        (alpha (B.circuits a).legs i) (betaRay (B.circuits a).legs i) := by
  have G := (Tail.Fan.normal_data (by omega : 3 ≤ n) hK).self_of_nhds
  rw [regular_zero _ hK] at G
  obtain ⟨hc,w,a,_,he,hL,hF,_⟩ := hm
  have hf := visits h₅ G hc h he
  exact ⟨hc,w,a,he,hL,hF,measured he hf,hf⟩

theorem Matches.open_visit (h₅ : 5 ≤ n) (hK : Regular n K) (h : C.Located K)
    (hm : C.Matches B) {j : Fin (k+1)} (hj : j ∈ C.cuts) (ht : T j < 3/4) :
    X (previous j) ∈ interior K.pts ∧ X j ∈ interior K.pts ∧
    ∀ b, Legal (readings (e j) (X (previous j)) (X j) 0 b).1 := by
  have H := (near_tables h₅ hK).self_of_nhds
  have G := (Tail.Fan.normal_data (by omega : 3 ≤ n) hK).self_of_nhds
  rw [regular_zero _ hK] at H G
  obtain ⟨hc,_,_,_,_,_,_,hf⟩ := hm.physical h₅ hK h
  obtain ⟨i,rfl⟩ := enumerate hc hj
  rw [← C.corner _ hj,cornerTime] at ht
  exact ⟨at_open_center H G ((le_add_of_nonneg_right dist_nonneg).trans_lt ht) (hf i).left,
    at_open_center H G ((le_add_of_nonneg_left dist_nonneg).trans_lt ht) (hf i).right,
    (hf i).legal⟩

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
