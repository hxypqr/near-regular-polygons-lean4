import Polygon.HeatGermTheorem
import Polygon.HeatSpectrumBlocks

/-! # The same wave estimates give all analytic invariant germs -/
noncomputable section
namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors HeatSample
variable {n : ℕ} [NeZero n] {R : Body}

theorem block_germs (hn : 3 ≤ n) (hR : Regular n R)
    (hw : ∀ e : n = 6, HexBlockComparison (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.AxisData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    AnalyticGeneration hn hR (Module.finrank ℝ (Indecomposables n)) := by
  have w : WaveRemainders hn hR := ⟨fun e => (hw e).words.expansion,
    fun h k => (((hg h k).truncated.catalogs).bands k).words⟩
  exact rank_germs hn hR w.data.path.physical.rank

end Polygon
