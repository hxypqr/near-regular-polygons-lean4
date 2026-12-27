import Polygon.ConvexLowOrder
import Polygon.OrbitBandCatalog
import Polygon.OrbitHexWaveLocalCharts

/-! # Local propagation and geometric words suffice for high-order rigidity -/
noncomputable section
namespace Polygon
variable {n : ℕ} [NeZero n] {R : Body}

theorem local_wave_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (hw : ∀ e : n = 6, Hexagon.Packet.LocalCharts (by decide) (e ▸ hR : Regular 6 R))
    (hg : 5 ≤ n → n ≠ 6 → Transfer.Shear.Catalogs hn hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α :=
  general_wave_inverse hn hR (fun e => (hw e).localizations) (fun h k => (hg h k).bands k)

theorem local_wave_high (hn : 5 ≤ n) (hR : Regular n R)
    (hw : ∀ e : n = 6, Hexagon.Packet.LocalCharts (by decide) (e ▸ hR : Regular 6 R))
    (hg : n ≠ 6 → Transfer.Shear.Catalogs (by omega) hR) :
    Rigidity n R ∧ Stability n R (1 / (n:ℝ)) := by
  have hs := (local_wave_inverse (by omega) hR hw (fun _ => hg)).2 _ (sharp_exponent hn)
  exact ⟨hs.unique (sharp_exponent hn).1,hs⟩

end Polygon

