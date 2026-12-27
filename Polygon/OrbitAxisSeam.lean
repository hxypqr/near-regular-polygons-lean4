import Polygon.OrbitAxisSlot
import Polygon.OrbitSeamCoefficient

/-! # Exact sign and geometry of a path with reflected seam charts

In the development acting on the target of a leg the inverse chart
change precedes the direct image. At the final sample it precedes the
last free segment to the tip. Thus every corner-to-corner arm carries
all its intermediate chart changes, each exactly once. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


namespace Join
variable (J : G.Join)

def route (J : G.Join) (i : Fin (k+1)) : ℕ → List (Fin n)
  | 0 => []
  | d+1 => J.route i d ++ (J.word (i+(d:Fin (k+1)))).reverse ++
      developments e G.image (i + (d:Fin (k+1)) + 1)

def parity (J : G.Join) : ℝ := (-1:ℝ)^(∑ i, (J.word i).length)

def incidence (i : Fin (k+1)) := (J.word (previous i)).length + G.hitsAt i

lemma along (H : G.Located R) (i : Fin (k+1)) (hi : i ∈ G.cuts) (d : ℕ)
    (hd : ∀ j < d, i+(j:Fin (k+1))+1 ∉ G.cuts) :
    Straight 0 (J.route i d) (tip (e i+1)) (G.entering i)
      (X (i+(d:Fin (k+1)))) (G.entering (i+(d:Fin (k+1))))
      (radial e X i + segmentTime T i d) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero,add_zero,route,segmentTime,Finset.range_zero,Finset.sum_empty,
      entering,before,if_pos hi,radial]
    exact Straight.segment 0 [] _ _
  | succ d ih =>
    have hw (j) : Straight 0 (J.word j).reverse (X j) (G.entering j) (X j) (G.leaving j) 0 := by
      intro t
      rw [Ray.line,Ray.line,zero_add,Path.iso_reverse,←J.ray]
      exact (Path.iso 0 (J.word j)).symm_apply_apply _
    have hl := (ih fun j hj => hd j (by omega)).concat (hw _)
    rw [add_zero] at hl
    rw [Nat.cast_succ,←add_assoc i,segmentTime,Finset.sum_range_succ,←add_assoc]
    exact hl.concat (H.straight_step _ (hd d (by omega)))

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

def arm (i : Fin r) :=
  J.route (atSlot hc i) (between hc i) ++ (J.word (atSlot hc (i+1)-1)).reverse

theorem straight_arm (H : G.Located R) (i : Fin r) :
    Straight 0 (J.arm hc i) (point (label hc i) 0)
      (unitDir (start hc i - point (label hc i) 0)) (point (label hc (i+1)) 0)
      (unitDir (point (label hc (i+1)) 0 - last hc i)) (length hc i) := by
  have hw (j) : Straight 0 (J.word j).reverse (X j) (G.entering j) (X j) (G.leaving j) 0 := by
    intro t
    rw [Ray.line,Ray.line,zero_add,Path.iso_reverse,←J.ray]
    exact (Path.iso 0 (J.word j)).symm_apply_apply _
  have ht := (J.along H _ (marked hc i) _ (no_intermediate hc i)).concat (hw _)
  rw [add_zero,eq_sub_of_add_eq (CutOrder.arrival hc i),
    leaving,after,sub_add_cancel,if_pos (marked hc _),entering,before,if_pos (marked hc _)] at ht
  rw [pathWord_time hc i]
  simpa only [List.append_nil] using!
    ht.concat (Straight.segment 0 [] (last hc i) (tip (label hc (i+1))))

lemma route_length (i : Fin r) (d : ℕ) (hd : d ≤ between hc i) :
    ((J.route (atSlot hc i) d).length:ℝ) =
      ∑ j ∈ Finset.range d, (J.incidence (atSlot hc i + (j:Fin (k+1)) + 1):ℝ) := by
  induction d with
  | zero => simp [route]
  | succ d ih =>
    rw [route,List.length_append,List.length_append,List.length_reverse,Nat.cast_add,Nat.cast_add,
      ih (Nat.le_of_succ_le hd),Finset.sum_range_succ,incidence,previous_sub,add_sub_cancel_right,
      hitsAt,if_neg (no_intermediate hc i d hd),Nat.cast_add,add_assoc]

lemma arm_hits : ∑ i, (J.arm hc i).length =
    (∑ i, (J.word i).length) + ∑ i, G.hitsAt i := by
  have he (i) : ((J.arm hc i).length:ℝ) = charge hc (fun j => J.incidence j) i := by
    rw [arm,List.length_append,List.length_reverse,Nat.cast_add,J.route_length hc _ _ le_rfl,
      charge,Finset.sum_range_succ,CutOrder.arrival,incidence,previous_sub,hitsAt,
      if_pos (marked hc _),add_zero]
  have h := partition hc (fun j => (J.incidence j : ℝ))
  simp_rw [←he] at h
  have hs : ∑ i, (J.arm hc i).length = ∑ i, J.incidence i := by exact_mod_cast h
  rw [hs]
  unfold incidence
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [previous_sub,sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-1:Fin (k+1))) (fun i => (J.word i).length)

lemma signed_flux : J.parity * ((∏ i, G.factors i) * ∏ i, (√(length hc i))⁻¹) =
    flux hc (J.arm hc) := by
  rw [flux_factors hc,parity,flux,flux,J.arm_hits hc,pathWord_hits,pow_add,mul_assoc]

end Join

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
