import Polygon.OrbitHexPhysicalVariation
import Polygon.OrbitHexRaw

/-! The two geometric representatives give exactly the rows formed from
the squared-length differentials.  Arithmetic specialization and the
localized wave estimates are separate hypotheses. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real Module OrbitMark OrbitFactor Transfer Wave Concrete

variable {ι : Type} [Fintype ι] {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {A : Invariants 6 ι} {b : ℕ}

lemma trials_pos (i : Fin 12) : 0 < trials i := by fin_cases i <;> decide

def weighted (A : Invariants 6 ι) (b d : ℕ) :=
  w₁ b • A.presentationMap.project (power d (row b true)) +
  w₂ b • A.presentationMap.project (power d (row b false))

lemma normalized {P : Hexagon.Pair 6} (hb : 0 < b) (hm : Matches hb P) (d : ℕ) :
    P.normalizedRow A b d = weighted A b d := by
  rw [Hexagon.Pair.normalizedRow,variation hb hm,variation hb hm,weighted]

theorem entryData (m : ∀ i, Matrix (Fin (width i)) (Fin (width i)) ℂ)
    (d : ι → ℕ) (u v : ∀ i, Fin (width i) → Row ι)
    (P : Fin 12 → Hexagon.Pair 6) (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hm : ∀ i j k, Compatible i j k (m i j k)) (hd : Grading A d)
    (hg : ∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈
      Submodule.span ℝ (Set.range (u i) ∪ Set.range (v i)))
    (hb : ∀ i j, (P (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hw : ∀ i, Matches (trials_pos i) (P i))
    (hr : ∀ i j, (∑ k, ((m i j k).re • u i k - (m i j k).im • v i k)) =
      weighted A (trials (sample i j)) (i.val+1))
    (hi : ∀ i j, (∑ k, ((m i j k).re • v i k + (m i j k).im • u i k)) = 0) :
    EntryData hn hR A := by
  refine ⟨m,d,u,v,P,cut,hm,hd,hg,hb,fun i => honeycomb _ (hw i),?_,hi⟩
  intro i j
  rw [hr,normalized _ (hw _)]

def raw (F : Concrete.Coordinates A) (i : Fin 6) (j k : Fin (width i)) (o : Bool) : ℝ :=
  A.presentationMap.project (power (i.val+1) (row (trials (sample i j)) o)) (F.dual i k)

theorem raw_eq (F : Concrete.Coordinates A) (P : Fin 12 → Hexagon.Pair 6)
    (hw : ∀ i, Matches (trials_pos i) (P i))
    (i : Fin 6) (j k : Fin (width i)) (o : Bool) : F.raw P i j k o = raw F i j k o := by
  rw [Concrete.Coordinates.raw,variation _ (hw _),raw]

theorem of_words (F : Concrete.Coordinates A) (P : Fin 12 → Hexagon.Pair 6)
    (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (P (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hw : ∀ i, Matches (trials_pos i) (P i))
    (r : ∀ i, Fin (width i) → Fin (width i) → Bool → ZMod 10009)
    (hr : ∀ i j k o, (↑(raw F i j k o),r i j k o) ∈ Special.clear both)
    (hs : ∀ i j k, table₁ (sample i j) * r i j k true + table₂ (sample i j) * r i j k false =
      matrix (width i) (block i) j k) : EntryData hn hR A := by
  refine F.of_raw P cut hb (fun i => honeycomb _ (hw i)) r ?_ hs
  intro i j k o
  rw [raw_eq F P hw]
  exact hr i j k o

end Polygon.Hexagon.Physical

