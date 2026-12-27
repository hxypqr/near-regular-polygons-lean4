import Polygon.OrbitUnfoldBalance

/-! # From clock integrals on individual words to grouped multiplicities -/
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
def group (B : CircuitFamily n r k) (z : space n →ₗ[ℝ] ℝ) : Channel k →ₗ[ℝ] ℝ where
  toFun v := massAt B v z
  map_add' a b := by simp [massAt,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by simp [massAt,mul_assoc,Finset.mul_sum]

namespace Scan
variable (U : Scan hn hR B)
    (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
    (A : Mobile.Origins B U.grid.Y U.radius)

def origin (E) (w : U.grid.Y.SlotWord (U.grid.clock E)) (i : Fin k) :=
  ∫ t in Icc 0 B.L, U.grid.F.registered H U.radius 0 E w (A.X i t)

def Local (a : ℝ) :=
  ∀ E, Isolated E → ∀ w (hw : included U.grid E w), (U.full.spot E w hw).Fixed r →
    ∀ z ∈ Finset.univ.image B.first,
      massAt B (U.full.localWeights U.arms E w) z =
        massAt B (fun i => a * U.origin H A E w i) z

theorem origin_sum (a : ℝ) :
    (∑ T ∈ isolatedSets U.Q.n, ∑ E ∈ T.powerset, ((-1:ℝ)^(T \ E).card) •
      ∑ w : U.grid.Y.SlotWord (U.grid.clock E), (fun i => a * U.origin H A E w i : Channel k)) =
      fun _ => a*B.L := by
  funext i
  have h : (∑ T ∈ isolatedSets U.Q.n, ∑ E ∈ T.powerset, (-1:ℝ)^(T \ E).card *
       ∑ w : U.grid.Y.SlotWord (U.grid.clock E), U.origin H A E w i) = B.L :=
    U.grid.F.signed_integral H U.grid.F.ready.self_of_nhds B.pos.le (A.hX i) (A.hx i)
  conv_rhs => rw [← h]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem balance {a : ℝ} (hl : U.Local H A a)
    (hp : ∀ E (w : U.grid.Y.SlotWord (U.grid.clock E)) i, U.origin H A E w i ≠ 0 →
      ∃ hw : included U.grid E w, (U.full.spot E w hw).Fixed r) :
    Balanced B U.realWeights a := by
  intro z hz
  change group B z (U.full.weights U.arms) = group B z (fun _ => a*B.L)
  rw [← U.origin_sum H A a,Complete.weights]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun T ht => sum_congr rfl fun E he => ?_
  apply congrArg (_ • ·)
  apply sum_congr rfl
  intro w _
  by_cases h : ∃ hw : included U.grid E w, (U.full.spot E w hw).Fixed r
  · obtain ⟨hw,hf⟩ := h
    exact hl E (CornerCutoff.erased_isolated ht he) w hw hf z hz
  have ho (i) : U.origin H A E w i = 0 := by_contra fun h₁ => h (hp E w i h₁)
  have h₀ : U.full.localWeights U.arms E w = 0 := by
    unfold Complete.localWeights
    split
    next hw => exact dif_neg (fun h₁ => h ⟨hw,h₁⟩)
    rfl
  simp [h₀,ho]
  exact (map_zero (group B z)).symm

end Scan


end Polygon.Transfer.NormalForm.Sectors.Unfold
