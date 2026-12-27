import Polygon.OrbitStageHex
import Polygon.OrbitUnfoldRecord

/-! # Prescribing the moving trace record on every genuine passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Unfold

open Stage Mesh
variable [NeZero m] {B : CircuitFamily n m k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η}

def Record.Honest (U : Record G δ) : Prop :=
  ∀ E w hw, HasCode G.Y ℓ (G.clock E) w → (U.spot E w hw).Fixed m

theorem prescribe (hd : Resolves ℓ δ) (hr : Ready G.Y G.Z ℓ η δ)
    (hp : Prescribed G.Y G.Z ℓ η δ) (ht : Classifies G δ) :
    ∃ U : Record G δ, U.Honest := by
  have hu (E) (w : G.Y.SlotWord (G.clock E)) (hw : w ∈ kept G E) :
      ∃ A : Spot G.Y G.Z ℓ η δ (G.clock E) w, HasCode G.Y ℓ (G.clock E) w → A.Fixed m := by
    by_cases hc : HasCode G.Y ℓ (G.clock E) w
    · obtain ⟨A,hA⟩ := hp _ _ hc
      exact ⟨A,fun _ => (ht _ _ (Finset.mem_filter.mp hw).2 A).resolve_left hA⟩
    exact ⟨Classical.choice (hr _ _ (Finset.mem_filter.mp hw).1),fun h => (hc h).elim⟩
  choose p hu using hu
  exact ⟨⟨p,fun E w hw => (sheet_of (p E w hw) hd).2.choose,
    fun E w hw => (sheet_of (p E w hw) hd).2.choose_spec,
    fun E w hw => ht _ _ (Finset.mem_filter.mp hw).2 (p E w hw)⟩,hu⟩

theorem select_record (h₅ : 5 ≤ n) (hℓ : 0 < ℓ)
    (δ : Accuracy Q) (hδ : ∀ S e X, Reference Q ℓ S e X → 0 < δ S e X)
    (hd : Resolves ℓ δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ Q.radius ∧ ∀ G : Tuned B Q ℓ η, Classifies G δ →
      ∃ U : Record G δ, U.Honest := by
  filter_upwards [ready h₅ hℓ δ hδ,prescribed h₅ hℓ δ hδ,
    (eventually_le_nhds (Q.pos.trans Q.short)).filter_mono nhdsWithin_le_nhds]
    with η hr hp hη
  exact ⟨hη,fun G => prescribe hd (hr G.scale G.short) (hp G.short)⟩

theorem Record.Honest.physical {U : Record G δ} (hu : U.Honest) (hη : η ≤ Q.radius)
    {A : PhysicalSamples B Q ℓ G.clock} (hf : Fitted A)
    {E} {w : G.Y.SlotWord (G.clock E)} (hw : w ∈ kept G E) {i}
    (hp : A.Passage G.Y E w i) : (U.spot E w hw).Fixed m :=
  hu E w hw (physical_code G.confined G.short hη G.scale hf hp)

theorem Record.Honest.zero {U : Record G δ} (hu : U.Honest) (hη : η ≤ Q.radius)
    {A : PhysicalSamples B Q ℓ G.clock} (hf : Fitted A)
    {E} {w : G.Y.SlotWord (G.clock E)} (hw : w ∈ kept G E)
    (hv : (U.spot E w hw).Varying) (x : space n) (s : ℝ) :
    Mobile.amount B G.F A.ordered (A.origins G.Y) G.C x E w s = 0 :=
  A.no_origin G.F (fun _ hp => (hu.physical hη hf hw hp).1 hv) _ _ _

section
open Hexagon Hexagon.Physical
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}
    {G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η}
    {δ : Accuracy P}

theorem Record.Honest.hex {U : Record G δ} (hu : U.Honest) (hη : η ≤ P.radius)
    {A : HexSamples P ℓ G.clock} (hf : HexFitted A)
    {E} {w : G.Y.SlotWord (G.clock E)} (hw : w ∈ kept G E) {i}
    (hp : A.Passage G.Y E w i) : (U.spot E w hw).Fixed 3 :=
  hu E w hw (hex_code G.confined G.short hη G.scale hf hp)

theorem Record.Honest.zero_hex {U : Record G δ} (hu : U.Honest) (hη : η ≤ P.radius)
    {A : HexSamples P ℓ G.clock} (hf : HexFitted A) (ht : P.t < 1)
    {E} {w : G.Y.SlotWord (G.clock E)} (hw : w ∈ kept G E)
    (hv : (U.spot E w hw).Varying) (x : space 6) (s : ℝ) :
    Mobile.amount (Hexagon.Physical.family (trials_pos j)) G.F A.ordered
      (A.origins G.Y ht) G.C x E w s = 0 :=
  A.no_origin ht G.F (fun _ hp => (hu.hex hη hf hw hp).1 hv) _ _ _

end
end Unfold
end Polygon.Transfer.NormalForm.Sectors
