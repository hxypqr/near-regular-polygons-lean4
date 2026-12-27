import Polygon.OrbitRouteClockGap

/-! # A mesh cut can be close to at most one selected corner -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body}
    {hn : 3 ≤ n} {hR : Regular n R} {h₅ : 5 ≤ n}
    {S : Shear.Selection n (canonical h₅).available (Fin m)}

lemma corner_margins {x y t b δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ t) (hy' : y ≤ t) {q N : ℕ} (hq : 1 ≤ q) (hN : q ≤ N+1)
    (h : ∀ k : ℕ, k ≤ N+2 → δ ≤ |b-k*t|) (he : b = q*t-(y-x)) :
    δ ≤ min x (t-x) + min y (t-y) := by
  have h₀ := h q (by omega)
  have h₁ := h (q-1) (by omega)
  have h₂ := h (q+1) (by omega)
  rw [Nat.cast_sub hq,Nat.cast_one] at h₁
  rw [Nat.cast_add,Nat.cast_one] at h₂
  rcases min_choice x (t-x) with h₃|h₃ <;> rcases min_choice y (t-y) with h₄|h₄ <;>
    rw [h₃,h₄] <;> by_contra! hh
  · exact h₀.not_gt (abs_lt.mpr (by constructor <;> linarith))
  · exact h₁.not_gt (abs_lt.mpr (by constructor <;> linarith))
  · exact h₂.not_gt (abs_lt.mpr (by constructor <;> linarith))
  · exact h₀.not_gt (abs_lt.mpr (by constructor <;> linarith))

namespace SampledCycle
variable {P : Subdivision hn hR (∑ i, S.length i)}
    {O : Fin k → Order n m (Fin m)} (I : IsolatedWindow h₅ hR S O)

def margin {Y : Mesh P} (a : Fin n) (s : StringPath Y) :=
  min (s.entry a) (P.t-s.entry a)

lemma entry_bound {Y : Mesh P} {a : Fin m → Fin n} {s : Fin m → StringPath Y}
    (c : SampledCycle a s) (i : Fin m) :
    0 ≤ (s i).entry (a i) ∧ (s i).entry (a i) ≤ P.t := by
  have h := c.corner (i-1)
  rw [sub_add_cancel] at h
  exact ⟨dist_nonneg,(le_add_of_nonneg_left (show 0 ≤ (s (i-1)).leave (a i) from dist_nonneg)).trans_eq h⟩

include I in
theorem uniform_margin (P : Subdivision hn hR (∑ i, S.length i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Y : Mesh P}, Y.ε ≤ P.radius →
      ∀ {a : Fin m → Fin n} {s : Fin m → StringPath Y}, SampledCycle a s →
      ∀ i j, i ≠ j → δ ≤ margin (a i) (s i) + margin (a j) (s j) := by
  obtain ⟨δ,hδ,hg⟩ := ordered_clock_gap P O
  refine ⟨δ,hδ,?_⟩
  intro Y hε a s c
  obtain ⟨_,_,l,hl⟩ := I.arms (a:=a) (c.arcs h₅ hε)
    (by rw [c.duration,sub_self,abs_zero]; exact I.positive)
  have ht (i) : ((O l).legs h₅ S i).length 0 = (s i).time (a i) (a (i+1)) := (hl i).2.2.1
  have hu (i j : Fin m) (hij : i < j) :
      δ ≤ margin (a i) (s i) + margin (a j) (s j) := by
    obtain ⟨q,hq,hN,he⟩ := c.period_count hij
    have hb := hg.self_of_nhds l i j hij
    simp only [ht] at hb
    exact corner_margins (c.entry_bound i).1 (c.entry_bound j).1
      (c.entry_bound i).2 (c.entry_bound j).2 hq hN hb he
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hu _ _ h
  rw [add_comm]
  exact hu _ _ h

end SampledCycle
end Polygon.Transfer.NormalForm.Sectors
