import Polygon.OrbitHexWavePartition
import Polygon.OrbitHexWaveSchedule
import Polygon.OrbitHexWaveClearance
import Polygon.OrbitHexWaveConeGap
import Polygon.OrbitHexWaveMaskFamily

/-! Time-sliced propagation on the physical deformed polygon.
All trace terms are sums of traces of classified spatial itineraries.
The decomposition of the raw trace is a theorem. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Transfer OrbitMark Physical Spectral
attribute [local instance] Spectral.pathFinite

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {x : space 6} {b d : ℕ}

abbrev Class (U : Routes j) (b d : ℕ) := ↥U.pool ⊕ Fin b ⊕ Fin d

structure Itineraries (U : Routes j) (b d : ℕ) where
  stops : ℝ → ℝ → List Step
  duration : ∀ h s, time (stops h s) = baseLength (trials j)
  classify : ∀ h s, Paths (stops h s) → Class U b d

namespace Itineraries
variable (T : Itineraries U b d) (hn : 3 ≤ 6) (hR : Regular 6 R)
    (C : Cutoff) (x : space 6)

open scoped Classical in
def block (i : Class U b d) (h s : ℝ) :=
  ∑ p : Paths (T.stops h s) with T.classify h s p = i,
    word (OrbitFactor.body hn hR (h • s • x)) C h (T.stops h s) p

theorem split {h : ℝ} (hh : 0 < h) (s : ℝ) :
    raw hn hR C (baseLength (trials j)) h (s • x) =
      (∑ D : ↥U.pool, T.block hn hR C x (.inl D) h s) +
      ((∑ i : Fin b, T.block hn hR C x (.inr (.inl i)) h s) +
        ∑ i : Fin d, T.block hn hR C x (.inr (.inr i)) h s) := by
  classical
  rw [raw_words C hn hR hh _ (T.stops h s) (T.duration h s)]
  have he := Finset.sum_fiberwise Finset.univ (T.classify h s)
    (word (OrbitFactor.body hn hR (h • s • x)) C h (T.stops h s))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at he
  exact he.symm

structure Classified : Prop where
  critical : ∀ D : ↥U.pool, ∃ F,
    StrictWindow D.val C (baseLength (trials j)) x F ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
        T.block hn hR C x (.inl D) h s = average (baseLength (trials j)) (F h s)
  four : ∀ i, Strict.LocalKernels (T.block hn hR C x (.inr (.inl i)))
  off : ∀ i, Discarded (T.block hn hR C x (.inr (.inr i)))

variable {T hn hR C x}

theorem Classified.partition (H : T.Classified hn hR C x) :
    Nonempty (Partition hn hR U C x) := by
  classical
  choose F hf he using H.critical
  let L := fun D : Circuit 6 3 => if hD : D ∈ U.pool then F ⟨D,hD⟩ else 0
  refine ⟨⟨L,fun D hD => ?_,b,fun i => T.block hn hR C x (.inr (.inl i)),
    H.four,d,fun i => T.block hn hR C x (.inr (.inr i)),H.off,?_⟩⟩
  · simpa only [L,dif_pos hD] using hf ⟨D,hD⟩
  · filter_upwards [eventually_all.mpr he,self_mem_nhdsWithin] with h hh ht s hs
    rw [T.split hn hR C x ht s,← add_assoc]
    congr 2
    rw [← U.pool.sum_attach (fun D =>
      average (baseLength (trials j)) (L D h s))]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [hh D s hs]
    simp [L,D.property]

end Itineraries

def ClassifiedTraces (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, ∃ b d, ∃ T : Itineraries U b d, T.Classified hn hR C x

theorem ClassifiedTraces.partitions (H : ClassifiedTraces hn hR) : Partitions hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  refine ⟨C,U,hc,fun x => ?_⟩
  obtain ⟨_,_,_,hT⟩ := h x
  exact hT.partition

theorem ClassifiedTraces.closed (H : ClassifiedTraces hn hR) : Physical.Bounds hn hR :=
  H.partitions.closed

end Polygon.Hexagon.Packet
