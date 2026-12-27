import Polygon.CornerRateOrder

/-! Sorting any finite, positively spanning family of directions by
choosing the successor that minimizes the strictly positive turn. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential

def arcTurn (a b : ℝ) := if a < b then b-a else b+2*π-a

lemma turn_pos {a b} (ha : a ∈ Ico 0 (2*π)) (hb : b ∈ Ico 0 (2*π)) :
    0 < arcTurn a b := by
  unfold arcTurn
  split <;> linarith [ha.2,hb.1]

lemma turn_reverse {a b} (hab : a ≠ b) : arcTurn a b + arcTurn b a = 2*π := by
  unfold arcTurn
  split_ifs <;> rcases hab.lt_or_gt with h|h <;> linarith

lemma turn_predecessor {a b c} (ha : a ∈ Ico 0 (2*π)) (hb : b ∈ Ico 0 (2*π))
    (hc : c ∈ Ico 0 (2*π)) (hab : a ≠ b) (_hac : arcTurn a c < π)
    (hm : arcTurn a c ≤ arcTurn a b) : arcTurn a c < arcTurn b c := by
  unfold arcTurn at *
  rcases hab.lt_or_gt with h|h <;> split_ifs at * <;>
    linarith [ha.1,hb.1,ha.2,hb.2,hc.1,hc.2,pi_pos]

variable {m : ℕ}

structure Listed (u : Fin m → ℝ) : Prop where
  ne : Nonempty (Fin m)
  inj : Function.Injective u
  bounds : ∀ i, u i ∈ Ico 0 (2*π)
  span : ∀ i, ∃ j, arcTurn (u i) (u j) < π

namespace Listed
variable {u : Fin m → ℝ} (L : Listed u)

include L in
lemma best (i : Fin m) : ∃ j, ∀ k, arcTurn (u i) (u j) ≤ arcTurn (u i) (u k) := by
  haveI := L.ne
  obtain ⟨j,_,h⟩ := Finset.univ.exists_min_image (fun j => arcTurn (u i) (u j)) Finset.univ_nonempty
  exact ⟨j,fun k => h k (Finset.mem_univ _)⟩

def succ (i : Fin m) := (L.best i).choose
def gap (i : Fin m) := arcTurn (u i) (u (L.succ i))

lemma small (i : Fin m) : L.gap i < π := by
  obtain ⟨j,hj⟩ := L.span i
  exact ((L.best i).choose_spec j).trans_lt hj

lemma pred (i j : Fin m) (h : i ≠ j) : L.gap i < arcTurn (u j) (u (L.succ i)) :=
  turn_predecessor (L.bounds i) (L.bounds j) (L.bounds _) (L.inj.ne h)
    (L.small i) ((L.best i).choose_spec j)

lemma injective : Function.Injective L.succ := by
  intro i j h
  by_contra hn
  have h₁ := L.pred i j hn
  have h₂ := L.pred j i (Ne.symm hn)
  unfold gap at *
  rw [h] at *
  exact h₁.not_ge h₂.le

def perm := Equiv.ofBijective L.succ ⟨L.injective,Finite.surjective_of_injective L.injective⟩

def cycle (o : ℝ) : Cyclic (fun i => u i + o) L.gap where
  nonempty := L.ne
  next := L.perm
  gap i := ⟨turn_pos (L.bounds i) (L.bounds _),L.small i⟩
  adjacent i := by
    change u i+o+arcTurn (u i) (u (L.succ i)) = u (L.succ i)+o ∨
      u i+o+arcTurn (u i) (u (L.succ i)) = u (L.succ i)+o+2*π
    unfold arcTurn
    split
    · left; ring
    · right; ring
  between i j h := by
    let r := L.perm.symm i
    have hr : L.succ r = i := L.perm.apply_symm_apply i
    have he : L.gap r ≤ arcTurn (u j) (u i) := by
      rcases eq_or_ne r j with h'|h'
      · unfold gap
        rw [hr,h']
      have hp := L.pred r j h'
      rw [hr] at hp
      exact hp.le
    refine ⟨arcTurn (u i) (u j),⟨(L.best i).choose_spec j,?_⟩,?_⟩
    · change _ ≤ _ - L.gap r
      linarith [turn_reverse (L.inj.ne h)]
    unfold arcTurn
    split
    · left; ring
    · right; ring

end Listed
end Polygon.CornerRate
