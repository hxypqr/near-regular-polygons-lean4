import Polygon.HeatLocateLimit
import Polygon.HeatMoments

/-! # Localization of arbitrary convex competitors by finitely many heat samples -/
noncomputable section
namespace Polygon.HeatSample

theorem locate {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R)
    {r : ℝ} (hr : 0 < r) :
    ∃ (ε : ℝ) (J : ℕ), 0 < ε ∧ ∀ P K : Body, gap P R < ε →
      (∀ j : ℕ, j < J → |heat P ((j:ℝ)+1) - heat K ((j:ℝ)+1)| ≤ ε) → gap K R < r :=
  locate_of_samples hn hR (fun j => (j:ℝ)+1) (fun _ => by positivity)
    (fun _ h => from_moments h) hr

end Polygon.HeatSample
