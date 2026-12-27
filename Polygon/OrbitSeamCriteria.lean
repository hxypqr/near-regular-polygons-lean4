import Polygon.OrbitSeamLocal
import Polygon.OrbitSeamEmpty
import Polygon.OrbitSeamClock

/-! # Two local tests for the same moving mesh

These criteria are sufficient. Existence of the covers is a separate
problem. A word with no reference passage can be handled at the level
of the physical kernel even if some angles are geometric. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical
set_option maxHeartbeats 1000000

section
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n m k}

variable {P : Subdivision hn hR B.L} {ℓ η : ℝ}

def PhysicalDisks (G : Tuned B P ℓ η)
    (A : PhysicalSamples B P ℓ G.clock) : Prop :=
  ∀ x : space n, let U := (G.Y.atlas x).choose;
    ∀ E, Isolated E → ∀ w : G.Y.SlotWord (G.clock E), (∀ i, ¬ G.Y.nearTip ℓ (w i)) →
    A.Relevant G.Y G.Z E w →
      (∃ (q : ℕ) (V : Fin q → G.Y.Piece U x m), Nonempty
        (Mobile.Matching G.F A.ordered (A.origins G.Y) G.hc G.hd E w V)) ∨
      ((∀ i, ¬ A.Passage G.Y E w i) ∧ Nonempty
        (G.F.OffAxis (G.clock E) w (adjusted B G.hc) G.D x ((m:ℝ)/2-3/4)))

theorem PhysicalDisks.matching {G : Tuned B P ℓ η}
    {A : PhysicalSamples B P ℓ G.clock} (H : PhysicalDisks G A) : PhysicalMatch G A := by
  intro x
  let U := (G.Y.atlas x).choose
  have hU := (G.Y.atlas x).choose_spec
  have h := H x
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  refine ⟨_,b,U,hU,?_⟩
  intro E he w hw hr
  rcases h E he w hw hr with ⟨q,V,⟨hm⟩⟩ | ⟨ha,⟨hm⟩⟩
  · exact ⟨q,V,hm.compare (A.closed_clock G.Y) G.five b⟩
  · refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_,?_⟩
    · simpa only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,Mobile.localTrace] using
        hm.rate b (adjusted_away B G.hc) G.hd.away
    intro s _
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    exact (A.no_origin G.F ha G.C x s).symm

def PhysicalDiskCover (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n m k) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ P : Subdivision hn hR B.L, P.t + P.t < δ →
    ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ → (∀ η : ℝ, 0 < η → PhysicalOptions B P ℓ η) →
      ∃ η : ℝ, 0 < η ∧ ∃ (G : Tuned B P ℓ η) (A : PhysicalSamples B P ℓ G.clock),
        PhysicalDisks G A

theorem PhysicalDiskCover.core (H : PhysicalDiskCover hn hR B) :
    PhysicalCoreSymbols hn hR B := by
  obtain ⟨δ,hd,hh⟩ := H
  refine ⟨δ,hd,fun P hp => ?_⟩
  filter_upwards [hh P hp] with ℓ hl hpos ho
  obtain ⟨η,hη,G,A,hm⟩ := hl hpos ho
  exact ⟨η,hη,G,A,hm.matching⟩

end

section
variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {ℓ η : ℝ}

def HexDisks (ht : P.t < 1) (G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η)
    (A : HexSamples P ℓ G.clock) : Prop :=
  ∀ x : space 6, let U := (G.Y.atlas x).choose;
    ∀ E, Isolated E → ∀ w : G.Y.SlotWord (G.clock E), (∀ i, ¬ G.Y.nearTip ℓ (w i)) →
    A.Relevant G.Y G.Z E w →
      (∃ (q : ℕ) (V : Fin q → G.Y.Piece U x 3), Nonempty
        (Mobile.Matching G.F A.ordered (A.origins G.Y ht) G.hc G.hd E w V)) ∨
      ((∀ i, ¬ A.Passage G.Y E w i) ∧ Nonempty
        (G.F.OffAxis (G.clock E) w (adjusted (Hexagon.Physical.family (trials_pos j)) G.hc) G.D x ((3:ℝ)/2-3/4)))

theorem HexDisks.matching {ht : P.t < 1} {G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η}
    {A : HexSamples P ℓ G.clock} (H : HexDisks ht G A) : HexMatch ht G A := by
  intro x
  let U := (G.Y.atlas x).choose
  have hU := (G.Y.atlas x).choose_spec
  have h := H x
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  refine ⟨_,b,U,hU,?_⟩
  intro E he w hw hr
  rcases h E he w hw hr with ⟨q,V,⟨hm⟩⟩ | ⟨ha,⟨hm⟩⟩
  · exact ⟨q,V,hm.compare (A.closed_clock G.Y ht) G.five b⟩
  · refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_,?_⟩
    · simpa only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,Mobile.localTrace] using
        hm.rate b (adjusted_away (Hexagon.Physical.family (trials_pos j)) G.hc) G.hd.away
    intro s _
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    exact (A.no_origin ht G.F ha G.C x s).symm

def HexDiskCover (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ → ∀ ht : P.t < 1,
      ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ → (∀ η : ℝ, 0 < η → HexOptions P ℓ η) →
        ∃ η : ℝ, 0 < η ∧ ∃ (G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η)
          (A : HexSamples P ℓ G.clock), A.FineClock ∧ HexDisks ht G A

theorem HexDiskCover.core (H : HexDiskCover hn hR) :
    HexCoreSymbols hn hR := by
  intro j
  obtain ⟨δ,hd,hh⟩ := H j
  refine ⟨δ,hd,fun P hp ht => ?_⟩
  filter_upwards [hh P hp ht] with ℓ hl hpos ho
  obtain ⟨η,hη,G,A,hf,hm⟩ := hl hpos ho
  exact ⟨η,hη,G,A,hf,hm.matching⟩

end

end Polygon.Transfer.NormalForm.Sectors
