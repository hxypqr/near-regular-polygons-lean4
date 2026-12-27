import Polygon.OrbitCylinderShotCatalog

/-! # Rigidity from marks, first variations and wave estimates on the actual trajectories -/
noncomputable section
namespace Polygon
open Transfer.Shear.Core
variable {n : ℕ} [NeZero n] {R : Body}

theorem trajectory_wave_high (h₅ : 5 ≤ n) (hR : Regular n R)
    (hw : ∀ e : n = 6, Hexagon.Packet.LocalCharts (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ h₆ : n ≠ 6, ShotData h₅ h₆ (by omega) hR) :
    Rigidity n R ∧ Stability n R (1 / (n:ℝ)) :=
  twist_wave_high h₅ hR hw (fun h => (hg h).catalogs)

theorem trajectory_wave_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (hw : ∀ e : n = 6, Hexagon.Packet.LocalCharts (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6), ShotData h₅ h₆ hn hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α :=
  twist_wave_inverse hn hR hw (fun k h => (hg k h).catalogs)

end Polygon
