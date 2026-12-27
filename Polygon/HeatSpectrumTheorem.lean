import Polygon.HeatSpectrumExact
import Polygon.HeatSpectrumAxis
import Polygon.OrbitHexWindowExactWindows

/-! # Near-regular polygons, finite data and sharp heat exponents

The wave hypotheses are visible here. At orders three and four both
index sets of hypotheses are empty. -/
noncomputable section
namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors
variable {n : ℕ} {R : Body} {b : ℝ}

/-- Exact rigidity, measurements fixed before choosing the exponent,
and optimality for all finite choices of positive heat times. -/
def InverseConclusions (n : ℕ) (R : Body) (m : ℕ) (b : ℝ) : Prop :=
  Rigidity n R ∧ FixedObservations n R m b ∧
  ∀ (ι : Type) [Fintype ι] (t : ι → ℝ), (∀ i, 0 < t i) →
    ∀ α, 0 < α → LocalConvexHeat n R t α → Exponent n α

theorem FixedObservations.complete (hn : 3 ≤ n) (hR : Regular n R) {m : ℕ}
    (H : FixedObservations n R m b) : InverseConclusions n R m b := by
  refine ⟨?_,H,fun _ _ _ ht _ ha => heat_necessary hn hR ht ha⟩
  obtain ⟨_,_,_,J,hJ,hs⟩ := H
  obtain ⟨α,ha⟩ := HeatSample.admissible_exponent hn
  obtain ⟨r,C,hr,hC,h⟩ := hs α ha
  have H' : Stability n R α :=
    ⟨r,C,J,hr,hC,hJ,fun P K hp hx δ hd hu hm => h P K hp hx δ hd hu (.inr hm)⟩
  exact H'.unique ha.1

theorem low_complete (hn : 3 ≤ n) (hl : n ≤ 4) (hR : Regular n R) (hb : 0 < b) :
    InverseConclusions n R (4*n) b ∧
    InverseConclusions n R (4*n-2) b ∧
    ExactRange n R (4*n-2) b (((n:ℝ)-2)/(2*n)) := by
  letI : NeZero n := ⟨by omega⟩
  have H : FixedObservations n R (4*n-2) b := by
    rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · exact triangle_fixed hR hb
    · exact square_fixed hR hb
  exact ⟨(low_fixed hn hl hR hb).complete hn hR,H.complete hn hR,H.low_range hn hl hR⟩

theorem rank_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (H : RankInput hn hR) : InverseConclusions n R (4*n) b :=
  (rank_observations hn hR hb H).complete hn hR

theorem spatial_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexImageComparison (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.AxisData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b := by
  have w : WaveRemainders hn hR := ⟨fun e => (hw e).expansion,
    fun h k => (((hg h k).truncated.catalogs).bands k).words⟩
  exact rank_complete hn hR hb w.data.path.physical.rank

theorem hexagon_complete (hR : Regular 6 R) (hb : 0 < b)
    (hw : HexImageComparison (by decide) hR) : InverseConclusions 6 R 24 b :=
  spatial_complete (by decide) hR hb (fun e => by cases e; exact hw) (fun _ h => (h rfl).elim)

end Polygon

