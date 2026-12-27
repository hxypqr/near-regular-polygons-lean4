import Polygon.OrbitSpatialFamilyCoupled
import Polygon.OrbitSpatialWaveReturn
import Polygon.OrbitRoutePassageTimes

/-! # The exact intervening slot lists and their travel times -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


open CutOrder
open scoped Fin.CommRing
variable {k : ℕ} [NeZero k] {A : Finset (Fin (S.degree+1))}

def itinerary (ha : A.card = k) (i : Fin k) :=
  List.ofFn fun j : Fin (between ha i) =>
    atSlot ha i + (j.val:Fin (S.degree+1)) + 1

theorem itinerary_ne (ha : A.card = k) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k) :
    itinerary ha i ≠ [] := by
  intro h
  have he := congrArg List.length h
  simp only [itinerary,List.length_ofFn,List.length_nil] at he
  exact (between_pos ha hs i).ne' he

theorem itinerary_follow (ha : A.card = k) (i : Fin k) (X : Fin (S.degree+1) → Angular.Op) :
    (itinerary ha i).map X = CutOrder.follow ha X i := by
  rw [itinerary,List.map_ofFn]
  rfl

theorem itinerary_time (ha : A.card = k) (i : Fin k) :
    courseTime P S (itinerary ha i) = passage ha (elapsed P S) i := by
  rw [courseTime,itinerary,List.map_ofFn,List.sum_ofFn,passage,←Fin.sum_univ_eq_sum_range]
  rfl

theorem course_back (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (a : Fin (S.degree+1) → Fin Y.A.count)
    (ha : A.card = k) (i : Fin k) :
    Y.course G Z hc hd K z h S (fun j => a (previous j)) (itinerary ha i).reverse =
      (CutOrder.follow ha (CutOrder.back (fun j => G.m z (a j)) (Y.passes Z hc hd K h S)) i).prod := by
  rw [course,List.reverse_reverse,←itinerary_follow]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Mesh
