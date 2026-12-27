import Polygon.HeatSpectrumWords
import Polygon.OrbitHexWindowExactBlocks

/-! # Inverse conclusions using only the occupied or stationary hexagon blocks -/
noncomputable section
namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors
variable {n : ℕ} {R : Body} {b : ℝ}

theorem block_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexBlockComparison (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.AxisData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b :=
  word_complete hn hR hb (fun e => (hw e).words) hg

theorem hexagon_block_complete (hR : Regular 6 R) (hb : 0 < b)
    (hw : HexBlockComparison (by decide) hR) : InverseConclusions 6 R 24 b :=
  hexagon_word_complete hR hb hw.words

end Polygon

