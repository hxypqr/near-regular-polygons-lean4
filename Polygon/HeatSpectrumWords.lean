import Polygon.HeatSpectrumTheorem
import Polygon.OrbitHexWindowExactWordEnd

/-! # The full finite-observation conclusions with measured hexagon multiplicities -/
noncomputable section
namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors
variable {n : ℕ} {R : Body} {b : ℝ}

theorem word_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexWordComparison (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.AxisData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b := by
  have w : WaveRemainders hn hR := ⟨fun e => (hw e).expansion,
    fun h k => (((hg h k).truncated.catalogs).bands k).words⟩
  exact rank_complete hn hR hb w.data.path.physical.rank

theorem hexagon_word_complete (hR : Regular 6 R) (hb : 0 < b)
    (hw : HexWordComparison (by decide) hR) : InverseConclusions 6 R 24 b :=
  word_complete (by decide) hR hb (fun e => by cases e; exact hw) (fun _ h => (h rfl).elim)

end Polygon

