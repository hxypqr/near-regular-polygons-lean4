import Polygon.OrbitUnfoldOrigin
import Polygon.OrbitStageAxis
import Polygon.OrbitEscapeClockVector

/-! # Multiplicity of circular time origins in one stationary word -/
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


namespace Scan
variable (U : Scan hn hR B)
    (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
    (A : Mobile.Origins B U.grid.Y U.radius)
    {E : Finset (Fin (U.Q.n+1))}
    {w₀ : U.grid.Y.SlotWord (U.grid.clock E)} {hw : included U.grid E w₀}
    {u : Fin ((U.grid.clock E).degree+1) → Beam.Image} {N : ℕ}

def Covers (N : ℕ) :=
  ∀ E, Isolated E → ∀ w (hw : included U.grid E w) (hp : (U.full.spot E w hw).Fixed r)
      (u) (I : U.Labels hw u),
    ∃ M : Finset (Fin k), M.card = N ∧
      (∀ i ∈ M, B.first i = B.first (index U.arms hp I) ∧ B.W i = B.W (index U.arms hp I) ∧
        Registry.Reads B.L (U.along hw I) (Mobile.clockWeight U.grid.F H A E w i)) ∧
      ∀ i ∉ M, ∀ᵐ t ∂volume.restrict (Icc 0 B.L), Mobile.clockWeight U.grid.F H A E w i t = 0

theorem counted (hn' : 0 < N) (hc : U.Covers H A N) (hE : Isolated E)
    (hp : (U.full.spot E w₀ hw).Fixed r) (I : U.Labels hw u) (z : space n →ₗ[ℝ] ℝ) :
    massAt B (fun i => (N:ℝ)⁻¹ * U.origin H A E w₀ i) z =
      if B.first (index U.arms hp I) = z then
        (∫ t, U.along hw I t) * B.W (index U.arms hp I) else 0 := by
  obtain ⟨M,hM,hI,hO⟩ := hc E hE w₀ hw hp u I
  obtain ⟨hi,hs⟩ := U.regular hw hp I
  let b := index U.arms hp I
  let y := if B.first b = z then (∫ t, U.along hw I t) * B.W b else 0
  calc
    _ = ∑ i : Fin k, if i ∈ M then (N:ℝ)⁻¹ * y else 0 := by
      rw [massAt,Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ M
      · obtain ⟨ha,hb,hr⟩ := hI i h
        have he : U.origin H A E w₀ i = ∫ t, U.along hw I t := Registry.integral hr hi hs
        rw [if_pos h,ha,hb,he]
        unfold y b
        split <;> simp only [mul_assoc,mul_zero]
      have he : U.origin H A E w₀ i = 0 := integral_eq_zero_of_ae (hO i h)
      simp [he,h]
    _ = y := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
        nsmul_eq_mul,hM,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem local_of_cover (hn' : 0 < N) (hc : U.Covers H A N)
    (h₀ : ∀ E, Isolated E → ∀ w (hw : included U.grid E w), (U.full.spot E w hw).Fixed r →
      (¬ ∃ u, U.Labels hw u) → ∀ i, U.origin H A E w i = 0) :
    U.Local H A (N:ℝ)⁻¹ := by
  intro E hE w hw hp z _
  by_cases he : ∃ u, U.Labels hw u
  · obtain ⟨u,I⟩ := he
    rw [U.counted H A hn' hc hE hp I z]
    exact Clock.local_mass U hw hp I z
  rw [Clock.local_zero U hw hp he]
  simp [massAt,h₀ E hE w hw hp he]

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
