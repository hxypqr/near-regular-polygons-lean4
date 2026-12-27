import Polygon.OrbitHexPhysicalFamily

/-! A criterion for the hexagonal certificate using only the analytic
trace bounds and arithmetic in the marked homogeneous coordinates. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real Module OrbitMark OrbitFactor Transfer Wave Concrete

variable {ι : Type} [Fintype ι] {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {A : Invariants 6 ι}

def Bounds (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∃ cut : ∀ i : Fin 6, Fin (width i) → Cutoff,
    ∀ i j, (family (trials_pos (sample i j))).Bounds hn hR (cut i j) (i.val+1)

def Arithmetic (A : Invariants 6 ι) : Prop :=
  ∃ (m : ∀ i, Matrix (Fin (width i)) (Fin (width i)) ℂ)
    (d : ι → ℕ) (u v : ∀ i, Fin (width i) → Row ι),
    (∀ i j k, Compatible i j k (m i j k)) ∧ Grading A d ∧
    (∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈
      Submodule.span ℝ (Set.range (u i) ∪ Set.range (v i))) ∧
    (∀ i j, (∑ k, ((m i j k).re • u i k - (m i j k).im • v i k)) =
      weighted A (trials (sample i j)) (i.val+1)) ∧
    (∀ i j, (∑ k, ((m i j k).re • v i k + (m i j k).im • u i k)) = 0)

theorem data (hb : Bounds hn hR) (ha : Arithmetic A) : EntryData hn hR A := by
  obtain ⟨cut,hcut⟩ := hb
  obtain ⟨m,d,u,v,hm,hd,hg,hr,hi⟩ := ha
  exact entryData m d u v pairs cut hm hd hg hcut (fun i => pair_matches (trials_pos i)) hr hi

theorem data_of_raw (hb : Bounds hn hR) (F : Concrete.Coordinates A)
    (r : ∀ i, Fin (width i) → Fin (width i) → Bool → ZMod 10009)
    (hr : ∀ i j k o, (↑(raw F i j k o),r i j k o) ∈ Special.clear both)
    (hs : ∀ i j k, table₁ (sample i j) * r i j k true + table₂ (sample i j) * r i j k false =
      matrix (width i) (block i) j k) : EntryData hn hR A := by
  obtain ⟨cut,hcut⟩ := hb
  exact of_words F pairs cut hcut (fun i => pair_matches (trials_pos i)) r hr hs

theorem generation (hb : Bounds hn hR) (ha : Arithmetic A)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space 6 →L[ℝ] W}
    (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) 6 := (data hb ha).generation rfl Z S

end Polygon.Hexagon.Physical

