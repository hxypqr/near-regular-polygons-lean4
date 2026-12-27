import Polygon.OrbitUnfoldWord
import Polygon.OrbitStageRecord

/-! # A measured local wave formula with an explicit reference coefficient

No local trace expansion or pointwise disk cover is assumed. The remaining
identification with a prescribed list of orbits concerns the reference
coefficient alone. -/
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

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff


namespace Record
variable (U : Record G δ)

def answers : Answers G := fun E w =>
  if hw : w ∈ kept G E then
    value (U.spot E w hw) G.F (U.side E w hw) (adjusted B G.hc) G.D else 0

def coefficient (x : space n) (s : ℝ) := signed G U.answers x s

theorem observed (hd : Resolves ℓ δ) (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled G.C hn hR h (s • x) -
      h^((r:ℝ)/2-1) • U.coefficient x s) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  apply collect (a:=U.answers) b
  intro E w hw
  simp only [answers,dif_pos hw]
  exact word_rate G.F (NeZero.pos r) hd (Finset.mem_filter.mp hw).1 G.confined
    (adjusted_away B G.hc) G.hd (Stage.tuned_band G (U.spot E w hw))
    (U.check E w hw) (U.split E w hw) b x

theorem approximation (hd : Resolves ℓ δ)
    (h : ∀ x, ∀ s ∈ Icc (0:ℝ) 1, U.coefficient x s = B.frozen G.C (s • x)) :
    B.Approximation G.C hn hR := by
  intro x
  obtain ⟨M,hM⟩ := U.observed hd x
  have hu : Rate ((r:ℝ)/2-3/4) (fun t s => B.unscaled G.C hn hR t (s • x) -
      t^((r:ℝ)/2-1) • B.frozen G.C (s • x)) := by
    refine ⟨M,?_⟩
    filter_upwards [hM] with t ht s hs
    rw [← h x s hs]
    exact ht s hs
  simpa only [Rate,sub_add_sub_cancel] using hu.add (B.frozen_error G.C hn x)

end Record

end Polygon.Transfer.NormalForm.Sectors.Unfold
