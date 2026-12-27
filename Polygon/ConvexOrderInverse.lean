import Polygon.BridgeEdgeTheorem
import Polygon.OrbitHexWaveFull

/-! # Finite determination against all convex competitors

The two low orders need no diffractive wave input. For higher orders we
separate wave localization in order six from the general cyclic words.
-/
noncomputable section
namespace Polygon

variable {n : ℕ} [NeZero n] {R : Body}

theorem low_order_inverse (hn : 3 ≤ n) (hR : Regular n R) (hl : n ≤ 4) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α :=
  moving_small hn hR hl (moving_estimates hn hR)

theorem near_triangle_convex (hR : Regular 3 R) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon 3 P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, 0 < α → α < 1 / 6 → Stability 3 R α := by
  obtain ⟨hf,hs⟩ := low_order_inverse (by decide) hR (by decide)
  refine ⟨hf,fun α hα hu => hs α ⟨hα,?_,?_⟩⟩ <;> norm_num <;> linarith

theorem near_square_convex (hR : Regular 4 R) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon 4 P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, 0 < α → α < 1 / 4 → Stability 4 R α := by
  obtain ⟨hf,hs⟩ := low_order_inverse (by decide) hR (by decide)
  refine ⟨hf,fun α hα hu => hs α ⟨hα,?_,?_⟩⟩ <;> norm_num <;> linarith

theorem wave_inverse (hn : 3 ≤ n) (hR : Regular n R) (H : WaveRemainders hn hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α :=
  moving_inverse hn hR H (moving_estimates hn hR)

theorem general_wave_inverse (hn : 3 ≤ n) (hR : Regular n R)
    (hw : ∀ e : n = 6, Hexagon.Packet.Localizations (by decide) (e ▸ hR : Regular 6 R))
    (hg : 5 ≤ n → n ≠ 6 → Transfer.BandFormula hn hR) :
    (∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
      (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
    ∀ α : ℝ, Exponent n α → Stability n R α :=
  wave_inverse hn hR ⟨fun e => (hw e).expansion,fun h k => (hg h k).words⟩

end Polygon
