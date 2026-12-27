import Polygon.OrbitUnfoldScan
import Polygon.OrbitCoincidePhysical

/-! # Choosing the measured chart at the separating sampling scale -/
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
open Shear.Axis

theorem fine_general {h₅ : 5 ≤ n} {T : Shear.Selection n (canonical h₅).available (Fin r)}
    {O : Fin k → Shear.Order n r (Fin r)} (J : IsolatedWindow h₅ hR T O)
    (hr : 3 ≤ r) (hk : 0 < k) (hg : ∀ i, (O i).legal T.F)
    [Fact (0 < (Shear.Order.family O T h₅ hr hk hg).L)] :
    let B := Shear.Order.family O T h₅ hr hk hg
    ∃ U : Scan hn hR B, ∃ A : PhysicalSamples B U.Q U.radius U.grid.clock,
      (Tracked A ∧ ∀ E w i, A.Passage U.grid.Y E w i →
        ¬U.grid.Y.Overfull U.grid.Z (U.grid.clock E) w r) ∧
        Separates U.Q (fun i => AddCircle.liftIoc B.L 0 (A.route i)) := by
  intro B
  have hp : FamilyCurve.Physical R B := by
    intro i j
    have h := J.stable.stable.self_of_nhds i j
    rw [regular_zero _ hR] at h
    exact h
  obtain ⟨d,hd,ht⟩ := Stage.tracking h₅ hn hR B
  obtain ⟨b,hb',hb₀⟩ := Stage.separating h₅ hn hR B
  obtain ⟨a,ha,hc⟩ := Stage.count h₅ hn hR B
  obtain ⟨P,hP,hu⟩ := physical_core_trace h₅ hn hR hp
    (lt_min (by norm_num : (0:ℝ) < 3/8) (lt_min (lt_min hd ha) hb'))
  obtain ⟨hs,hb⟩ := lt_min_iff.mp hP
  obtain ⟨ℓ,hℓ,hg'⟩ := hu.exists
  obtain ⟨ρ,hρ,hv,hst⟩ := Stage.choose_stable (P:=P) h₅ hℓ (by linarith)
  obtain ⟨η,hη,hη',hq⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    (select_complete (B:=B) h₅ hℓ ρ hρ hv)).exists
  obtain ⟨G,⟨A⟩⟩ := hg' η hη
  obtain ⟨U⟩ := hq G (fun _ _ ho p => p.classified J hr hk hg rfl hs G.confined ho)
  exact ⟨⟨P,ℓ,η,ρ,G,by linarith [P.pos],hη',hv,hst,U,classified_arms J hr hk hg G ρ⟩,A,
    ⟨ht P (lt_min_iff.mp (lt_min_iff.mp hb).1).1 A,
      hc P (lt_min_iff.mp (lt_min_iff.mp hb).1).2 A G.short hη'⟩,hb₀ P (lt_min_iff.mp hb).2 A⟩

open Hexagon Hexagon.Physical

theorem fine_hex {hn : 3 ≤ 6} {hR : Regular 6 R} (j : Fin 12) [Fact (0 < baseLength (trials j))] :
    ∃ U : Scan hn hR (Hexagon.Physical.family (trials_pos j)),
      ∃ A : HexSamples U.Q U.radius U.grid.clock, (A.FineClock ∧ HexTracked A) ∧
        Separates U.Q (fun i => AddCircle.liftIoc (baseLength (trials j)) 0 (A.route i)) := by
  let B := Hexagon.Physical.family (trials_pos j)
  obtain ⟨d,hd,ht⟩ := Stage.tracking_hex hn hR j
  obtain ⟨b,hb',hb₀⟩ := Stage.separating_hex hn hR j
  obtain ⟨P,hP,_,hu⟩ := hexagon_core_trace hn hR j (lt_min (by norm_num : (0:ℝ) < 3/8) (lt_min hd hb'))
  obtain ⟨hs,hb⟩ := lt_min_iff.mp hP
  obtain ⟨ℓ,hℓ,hg⟩ := hu.exists
  obtain ⟨ρ,hρ,hv,hst⟩ := Stage.choose_stable (P:=P) (by decide) hℓ (by linarith)
  obtain ⟨η,hη,hη',hq⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    (select_complete (B:=B) (by decide) hℓ ρ hρ hv)).exists
  obtain ⟨G,A,hA⟩ := hg η hη
  obtain ⟨U⟩ := hq G (fun _ _ _ p => p.hex hs)
  exact ⟨⟨P,ℓ,η,ρ,G,by linarith [P.pos],hη',hv,hst,U,classified_hex_arms G ρ⟩,A,
    ⟨hA,ht P (lt_min_iff.mp hb).1 A⟩,hb₀ P (lt_min_iff.mp hb).2 A⟩

end Scan

end Polygon.Transfer.NormalForm.Sectors.Unfold
