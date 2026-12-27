import Polygon.OrbitUnfoldLocal
import Polygon.OrbitUnfoldRegistry
import Polygon.OrbitEscapeClockTotal

/-! # Registering a fixed word on one full turn of a physical orbit -/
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
variable (U : Scan hn hR B) {E : Finset (Fin (U.Q.n+1))}
    {w₀ : U.grid.Y.SlotWord (U.grid.clock E)} (hw : included U.grid E w₀)
    {u : Fin ((U.grid.clock E).degree+1) → Beam.Image}

abbrev Labels (hw : included U.grid E w₀) (u : Fin ((U.grid.clock E).degree+1) → Beam.Image) :=
  Mesh.Seed U.Q (U.grid.clock E) (U.grid.Y.A.edge ∘ w₀) (U.full.spot E w₀ hw).center u

def along (I : U.Labels hw u) (t : ℝ) :=
  U.grid.F.gateProduct U.radius 0 (Clock.sites (U.full.spot E w₀ hw)
    (U.full.side E w₀ hw) I t) w₀

theorem regular (hp : (U.full.spot E w₀ hw).Fixed r) (I : U.Labels hw u) :
    Integrable (U.along hw I) ∧ ∀ t, U.along hw I t ≠ 0 → |t| < B.L := by
  let p := U.full.spot E w₀ hw
  let m := U.full.side E w₀ hw
  have hm : Sheet p m := U.full.check E w₀ hw
  have ht := hm.2.self_of_nhds
  rw [regular_zero hn hR] at ht
  have he := U.extended.atlas hp (NeZero.pos r) I.hl U.grid.F w₀ rfl p.support m hm.1 ht
    (openBundle hp.strict) (openBundle_open hp.strict) (adjusted_away B U.grid.hc)
    U.grid.hd.away (Stage.tuned_band U.grid p)
  rw [dif_pos I] at he
  obtain ⟨hc,hk,_⟩ := he.clock_regular U.grid.hd
  have hf : ∀ i, ¬ U.grid.Y.nearTip U.radius (w₀ i) := by
    rcases hw with h|h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
    exact h.1
  have heq (t : ℝ) : I.clock U.grid.F rfl m t = weight m * U.along hw I t :=
    Clock.value p U.grid.F m I hf t
  have hpos : weight m ≠ 0 := by rw [weight_eq]; positivity
  constructor
  · have ha : Integrable (I.clock U.grid.F rfl m) := hc.continuous.integrable_of_hasCompactSupport hk
    have h := ha.const_mul (weight m)⁻¹
    exact h.congr (Eventually.of_forall fun t => by simp only [heq,inv_mul_cancel_left₀ hpos])
  intro t ht'
  have hz : I.clock U.grid.F rfl m t ≠ 0 := by rw [heq]; exact mul_ne_zero hpos ht'
  have h₁ : |t| ≤ p.d := Clock.bound p U.grid.F m I hz hm
  have h₂ := (sheet_of p U.extended.1).1
  have h₃ : U.Q.t ≤ B.L := by
    conv_rhs => rw [← U.Q.duration]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) U.Q.pos.le)
  linarith [U.Q.pos]

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
