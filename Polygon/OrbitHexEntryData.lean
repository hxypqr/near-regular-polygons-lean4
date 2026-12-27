import Polygon.OrbitHexEntries

/-! # Hexagon input for the planar inverse theorem

All matrices are complex. Compatibility is membership in the fixed
graph ring, so the supplied entries need no abstract coefficient ring
or maps. Degree coverage is checked on the coordinate projections.
-/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete
open Real Module OrbitMark OrbitFactor Transfer

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

def EntryData (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι) : Prop :=
  ∃ (m : ∀ i, Matrix (Fin (width i)) (Fin (width i)) ℂ)
    (d : ι → ℕ) (u v : ∀ i, Fin (width i) → Row ι)
    (pairs : Fin 12 → Pair n) (cut : ∀ i : Fin 6, Fin (width i) → Cutoff),
    (∀ i j k, Compatible i j k (m i j k)) ∧ Grading A d ∧
    (∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈
      Submodule.span ℝ (Set.range (u i) ∪ Set.range (v i))) ∧
    (∀ i j, (pairs (sample i j)).family.Bounds hn hR (cut i j) (i.val+1)) ∧
    (∀ i, (pairs i).Honeycomb (trials i)) ∧
    (∀ i j, (∑ k, ((m i j k).re • u i k - (m i j k).im • v i k)) =
      (pairs (sample i j)).normalizedRow A (trials (sample i j)) (i.val+1)) ∧
    (∀ i j, (∑ k, ((m i j k).re • v i k + (m i j k).im • u i k)) = 0)

theorem EntryData.hexRows (h : EntryData hn hR A) (ht : n = 6) : HexRows hn hR A := by
  obtain ⟨m,d,u,v,pairs,cut,hm,hd,hg,hb,hh,hr,hi⟩ := h
  exact from_entries ht m hm d hd u v hg pairs cut hb hh hr hi

theorem EntryData.generation (h : EntryData hn hR A) (ht : n = 6)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) n :=
  (h.hexRows ht).generation ht Z S

end Hexagon.Concrete
end Polygon
