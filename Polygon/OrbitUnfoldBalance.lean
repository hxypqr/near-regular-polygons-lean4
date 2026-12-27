import Polygon.OrbitUnfoldScan
import Polygon.OrbitDensityScaled

/-! # The remaining multiplicity test is a finite real identity at the reference polygon -/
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


open Finset

def massAt (B : CircuitFamily n r k) (v : Channel k) (z : space n →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => B.first i = z), v i * B.W i

def Balanced (B : CircuitFamily n r k) (v : Channel k) (a : ℝ) :=
  ∀ z ∈ Finset.univ.image B.first, massAt B v z = massAt B (fun _ => a*B.L) z

lemma grouped (v : Channel k) (y : space n) :
    evaluate (tone B C y) v =
      ∑ z ∈ Finset.univ.image B.first, massAt B v z •
        (CircuitFamily.scalar r 1 * Hexagon.Packet.profile C (z y)) := by
  change (∑ i, v i • tone B C y i) = _
  rw [← sum_fiberwise_of_maps_to (s:=univ) (g:=B.first) (t:=Finset.univ.image B.first)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_congr rfl fun z _ => ?_
  rw [massAt,Finset.sum_smul]
  refine sum_congr rfl fun i hi => ?_
  rw [tone,(mem_filter.mp hi).2,mul_smul_comm,smul_smul]

lemma Balanced.evaluate_eq {v : Channel k} {a : ℝ} (h : Balanced B v a)
    (C : Cutoff) (y : space n) :
    evaluate (tone B C y) v = a • B.frozen C y := by
  have he : evaluate (tone B C y) v = evaluate (tone B C y) (fun _ => a*B.L) := by
    rw [grouped,grouped]
    exact sum_congr rfl fun z hz => by rw [h z hz]
  rw [he]
  change (∑ i, (a*B.L) • (CircuitFamily.scalar r 1 *
    (B.W i • Hexagon.Packet.profile C (B.first i y)))) = _
  rw [← Finset.smul_sum,← Finset.mul_sum,← smul_mul_assoc,CircuitFamily.frozen,
    ← smul_mul_assoc]
  congr 1
  rw [CircuitFamily.scalar,CircuitFamily.scalar,smul_smul,smul_smul,mul_one,mul_left_comm,mul_comm (a * B.L)]

theorem Scan.approximation (U : Scan hn hR B) (h : Balanced B U.realWeights 1) :
    B.Approximation U.grid.C hn hR := by
  apply U.full.approximation U.arms U.extended
  intro x s _
  simpa only [one_smul,Scan.realWeights] using h.evaluate_eq U.grid.C (s • x)

theorem Scan.scaled (U : Scan hn hR B) {a : ℝ} (h : Balanced B U.realWeights a) :
    B.ScaledApproximation U.grid.C hn hR a := by
  intro x
  have hu := U.measured x
  simp_rw [h.evaluate_eq] at hu
  obtain ⟨M,hM⟩ := B.frozen_error U.grid.C hn x
  have hv : Rate ((r:ℝ)/2-3/4) (fun t s =>
      t^((r:ℝ)/2-1) • (a • B.frozen U.grid.C (s • x)) -
      t^((r:ℝ)/2-1) • (a • B.geometric U.grid.C t (s • x))) := by
    refine ⟨‖a‖ * M,?_⟩
    filter_upwards [hM] with t ht s hs
    rw [smul_comm _ a,smul_comm _ a,← smul_sub,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht s hs) (norm_nonneg a)
  simpa only [sub_add_sub_cancel] using hu.add hv


end Polygon.Transfer.NormalForm.Sectors.Unfold
