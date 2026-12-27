import Polygon.OrbitUnfoldField
import Polygon.OrbitStageChoice

/-! # Every wall of a stationary word is legal for both adjacent factors -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

lemma chord {p q : Plane} {k : ℕ} {t : ℝ} (hc : ContactArc z K p x y q k t) : dist p q ≤ t := by
  induction hc with
  | direct _ _ _ _ _ hc => exact hc.direct_bound
  | join _ _ _ _ _ ih ih' => exact (dist_triangle _ _ _).trans (add_le_add ih ih')

theorem walls (hf : A.Fixed r)
    (hm : ∀ j i, m j = some i → A.center j ∈ edge 0 i) :
    Walls Y S w A.center A.free m := by
  have H := Billiard.regular hn hR
  have G := (Tail.Fan.normal_data hn hR).self_of_nhds
  have hv := Y.fine.valid.self_of_nhds
  rw [regular_zero hn hR] at hv G
  have he := hf.1
  unfold Stage.Spot.Varying at he
  push Not at he
  obtain ⟨l,hl,_⟩ := he
  have ha := A.located (plan _ _ _ hl)
  have ha' (j : Fin (S.degree+1)) (i : Fin n) :
      centerFrame 0 i (A.center j) ≠ 0 := frame_nonzero _ _ (ha.off j _)
  have clear (j) (hj : j ∉ A.free) :
      m (previous j) = none ∧ m j = none := by
    have h (p) (hp : A.center p ∈ interior R.pts) : m p = none := by
      cases h : m p with
      | none => rfl
      | some i => exact ((H.edge_mem (hm p i h)).2 hp).elim
    exact ⟨h _ (hf.2.2.2 j hj).1,h _ (hf.2.2.2 j hj).2⟩
  have side (j k i) (hi : m k = some i) (hd : dist (A.center k) (A.center j) < 2*P.radius) :
      ∃ b, i = Wall.side (Y.A.edge (w j)) b := by
    obtain ⟨Q,hQ,hg⟩ := hv.2.2 (w j)
    apply Wall.incident H (hm k i hi) hQ hg
    linarith [dist_triangle (A.center k) (A.center j) (Y.A.c (w j)),A.cl j]
  refine ⟨fun j => ⟨A.high,G,ha.inside _,ha.inside _,ha' _ _,ha' _ _⟩,hm,?_,?_,clear⟩
  · intro j i hi
    apply side j _ i hi
    have hj : j ∈ A.free := by
      by_contra hn'
      rw [(clear j hn').1] at hi
      contradiction
    have hc := chord (ha.link j (by simpa [CornerPlan.plan,Stage.Spot.free] using hj))
    rw [← previous_sub] at hc
    apply hc.trans_lt
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.short,P.pos]
  intro j i hi
  apply side j _ i hi
  rw [dist_self]
  linarith [P.short,P.pos]


end Polygon.Transfer.NormalForm.Sectors.Unfold
