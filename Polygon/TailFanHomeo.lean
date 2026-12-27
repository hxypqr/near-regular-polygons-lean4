import Polygon.TailFanOffset
import Polygon.TailFanGlue

/-! # A global perturbation of the identity on the marked fan

The linear changes agree on the closed sectors. The displacement
therefore has a global Lipschitz bound of one half for all sufficiently
small markings. -/
noncomputable section
namespace Polygon
namespace Tail.Fan
open OrbitMark Filter Topology
open scoped NNReal

variable {n : ℕ} [NeZero n]

theorem displacement_small (hn : 3 ≤ n) :
    ∀ᶠ p in 𝓝 (0 : space n), LipschitzWith (1/2) (displacement hn p) :=
  (displacement_local hn).mono fun p hp =>
    glue sector (displacement hn p) (1/2) sector_closed (sector_cover hn) hp

theorem near_id (hn : 3 ≤ n) : ∀ᶠ p in 𝓝 (0 : space n),
    ∃ f : Plane → Plane, LipschitzWith (1/2) f ∧
      ∀ (i : Fin n) (x : Plane), x ∈ Physical.cell i → x + f x = forward p i x := by
  filter_upwards [displacement_small hn] with p hp
  exact ⟨displacement hn p,hp,displacement_cell hn p⟩

end Tail.Fan
end Polygon
