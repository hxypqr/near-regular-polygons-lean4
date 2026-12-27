import Polygon.ConvexOrderInverse
import Polygon.Reference

/-! # Existence and rigidity at the two low orders -/
noncomputable section
namespace Polygon

/-- The reference body and the neighbourhood are both constructed.
The competitor K is arbitrary in Body. -/
theorem convex_three_four {n : ℕ} (h : n = 3 ∨ n = 4) :
    ∃ R : Body, Regular n R ∧ Rigidity n R ∧
      (∃ ε : ℝ, ∃ m : ℕ, 0 < ε ∧ 0 < m ∧ ∀ P K : Body, NGon n P → gap P R < ε →
        (∀ j < m, eigen P j = eigen K j) → Congruent P K) ∧
      ∀ α : ℝ, Exponent n α → Stability n R α := by
  have hn : 3 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨R,hR⟩ := exists_regular hn
  obtain ⟨hf,hs⟩ := low_order_inverse hn hR (by omega)
  refine ⟨R,hR,?_,hf,hs⟩
  obtain ⟨ε,m,he,_,hf⟩ := hf
  exact ⟨ε,he,fun P K hp hpr heq => hf P K hp hpr fun j _ => congrFun heq j⟩

theorem convex_high_order {n : ℕ} [NeZero n] {R : Body} (hn : 5 ≤ n) (hR : Regular n R)
    (hw : WaveRemainders (by omega) hR) :
    Rigidity n R ∧ Stability n R (1 / (n:ℝ)) := by
  have hs := (wave_inverse (by omega) hR hw).2 _ (sharp_exponent hn)
  exact ⟨hs.unique (sharp_exponent hn).1,hs⟩

end Polygon
