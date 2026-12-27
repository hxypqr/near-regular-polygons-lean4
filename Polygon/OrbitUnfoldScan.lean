import Polygon.OrbitUnfoldWeights
import Polygon.OrbitStageCount
import Polygon.OrbitStageStable
import Polygon.OrbitStageAll

/-! # Existence of the measured local formula for all required families -/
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


structure Scan (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n r k) where
  Q : Subdivision hn hR B.L
  radius : ℝ
  error : ℝ
  scale : Accuracy Q
  grid : Tuned B Q radius error
  step : Q.t < 1
  small : error ≤ Q.radius
  extended : Extended radius scale
  stable : Stage.Stable radius scale
  full : Complete grid scale
  arms : ClassifiedArms grid scale

namespace Scan
variable (D₀ : Scan hn hR B)

def realWeights := D₀.full.weights D₀.arms

theorem measured (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => B.unscaled D₀.grid.C hn hR h (s • x) -
      h^((r:ℝ)/2-1) • evaluate (tone B D₀.grid.C (s • x)) D₀.realWeights) :=
  D₀.full.measured D₀.arms D₀.extended x

open Shear.Axis

theorem general {h₅ : 5 ≤ n} {T : Shear.Selection n (canonical h₅).available (Fin r)}
    {O : Fin k → Shear.Order n r (Fin r)} (J : IsolatedWindow h₅ hR T O)
    (hr : 3 ≤ r) (hk : 0 < k) (hg : ∀ i, (O i).legal T.F) :
    let B := Shear.Order.family O T h₅ hr hk hg
    ∃ U : Scan hn hR B, ∃ A : PhysicalSamples B U.Q U.radius U.grid.clock,
      Fitted A ∧ ∀ E w i, A.Passage U.grid.Y E w i →
        ¬U.grid.Y.Overfull U.grid.Z (U.grid.clock E) w r := by
  intro B
  have hp : FamilyCurve.Physical R B := by
    intro i j
    have h := J.stable.stable.self_of_nhds i j
    rw [regular_zero _ hR] at h
    exact h
  obtain ⟨d,hd,ht⟩ := Stage.fitting h₅ hn hR B
  obtain ⟨a,ha,hc⟩ := Stage.count h₅ hn hR B
  obtain ⟨P,hP,hu⟩ := physical_core_trace h₅ hn hR hp
    (lt_min (by norm_num : (0:ℝ) < 3/8) (lt_min hd ha))
  obtain ⟨hs,hb⟩ := lt_min_iff.mp hP
  obtain ⟨ℓ,hℓ,hg'⟩ := hu.exists
  obtain ⟨ρ,hρ,hv,hst⟩ := Stage.choose_stable (P:=P) h₅ hℓ (by linarith)
  obtain ⟨η,hη,hη',hq⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    (select_complete (B:=B) h₅ hℓ ρ hρ hv)).exists
  obtain ⟨G,⟨A⟩⟩ := hg' η hη
  obtain ⟨U⟩ := hq G (fun _ _ ho p => p.classified J hr hk hg rfl hs G.confined ho)
  exact ⟨⟨P,ℓ,η,ρ,G,by linarith [P.pos],hη',hv,hst,U,classified_arms J hr hk hg G ρ⟩,A,
    ht P (lt_min_iff.mp hb).1 A,hc P (lt_min_iff.mp hb).2 A G.short hη'⟩

open Hexagon Hexagon.Physical

theorem hex {hn : 3 ≤ 6} {hR : Regular 6 R} (j : Fin 12) :
    ∃ U : Scan hn hR (Hexagon.Physical.family (trials_pos j)),
      ∃ A : HexSamples U.Q U.radius U.grid.clock, A.FineClock ∧ HexFitted A := by
  let B := Hexagon.Physical.family (trials_pos j)
  obtain ⟨d,hd,ht⟩ := Stage.fitting_hex hn hR j
  obtain ⟨P,hP,_,hu⟩ := hexagon_core_trace hn hR j (lt_min (by norm_num : (0:ℝ) < 3/8) hd)
  obtain ⟨hs,hb⟩ := lt_min_iff.mp hP
  obtain ⟨ℓ,hℓ,hg⟩ := hu.exists
  obtain ⟨ρ,hρ,hv,hst⟩ := Stage.choose_stable (P:=P) (by decide) hℓ (by linarith)
  obtain ⟨η,hη,hη',hq⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    (select_complete (B:=B) (by decide) hℓ ρ hρ hv)).exists
  obtain ⟨G,A,hA⟩ := hg η hη
  obtain ⟨U⟩ := hq G (fun _ _ _ p => p.hex hs)
  exact ⟨⟨P,ℓ,η,ρ,G,by linarith [P.pos],hη',hv,hst,U,classified_hex_arms G ρ⟩,A,hA,ht P hb A⟩

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
