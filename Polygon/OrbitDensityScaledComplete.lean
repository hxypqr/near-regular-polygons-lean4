import Polygon.OrbitDensityScaledData
import Polygon.OrbitDensityScaledRank

/-! # From scaled observations to the general inverse conclusion -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}
    {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

/-- For the given n, the geometric observations may be rescaled independently.
Only the nonvanishing of each chosen normalization enters the proof. -/
theorem ScaledData.complete (h : ScaledData h₅ h₆ H hn hK) {b : ℝ} (hb : 0 < b) :
    InverseConclusions n K (4*n) b :=
  generation_complete hn hK hb h.generation

end Polygon.Transfer.Shear.Core.Arms
