import Polygon.OrbitUnfoldWalls
import Polygon.OrbitStageMobile

/-! # Full-plane oscillatory integrals with the actual wall multiplicity -/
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

def weight {k : ℕ} (m : Fin (k+1) → Option (Fin n)) : ℝ :=
  (↑(Seam.seams m).powerset.card : ℝ)⁻¹

omit [NeZero n] in
lemma weight_eq {k : ℕ} (m : Fin (k+1) → Option (Fin n)) :
    weight m = (2 ^ (Seam.seams m).card : ℝ)⁻¹ := by
  simp [weight,Finset.card_powerset]

variable (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (m : Fin (S.degree+1) → Option (Fin n)) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image)
def mass (C D : Cutoff) (x : space n) (k : ℕ) (h s : ℝ) :=
  physicalMass S.degree J.card (Y.slotPhase S w X J l (h • s • x))
    (fun v => (weight m:ℂ) * gate F w m (h • s • x) v.1 *
      Y.freeInterpolation S w J V l C D k (h,h • s • x,v)) h

lemma scaled (C D : Cutoff) (x : space n) (k : ℕ) (h s : ℝ) :
    mass F S w X J m V l C D x k h s =
      slotScale S J h * ((weight m:ℂ) * ∫ v, field F S w X J m V l C D k (h • s • x) h v) := by
  unfold mass physicalMass slotScale field
  conv_rhs => rw [inv_pow,mul_assoc,mul_left_comm]
  congr 2
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by ring

variable {S w X J m l}

def Sheet (A : Stage.Spot Y Z ℓ η ρ S w) (m : Fin (S.degree+1) → Option (Fin n)) :=
  (∀ j i, m j = some i → A.center j ∈ edge 0 i) ∧
  ∀ᶠ z in 𝓝 (0:space n), ∀ j, diskChart z (body hn hR z) (A.center j) (4*A.d) (m j)

end Polygon.Transfer.NormalForm.Sectors.Unfold
