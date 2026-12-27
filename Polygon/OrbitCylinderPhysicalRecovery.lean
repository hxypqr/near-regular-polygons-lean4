import Polygon.OrbitCylinderReframe
import Polygon.OrbitCylinderEveryTest

/-! # The same lifted re-cut proves atlas membership and word recovery -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Billiard
variable {n m r : ℕ} [NeZero n] {K : Body}

lemma Projected.framed (hn : 5 ≤ n) {j : ℤ} {s : Bool} {v l : ℝ}
    (h : Projected n K (atWall n j s v) l) :
    ∃ M : Leg n, Framed M (dx v l) (dy v l) ∧ (M.word = [] ∨ Trajectory K M 0) := by
  obtain ⟨M,hm,hl,i,hi⟩ := h.frame hn
  have he : ∃ a : ℤ, v = bearing M - a*(π/n) ∨ v = -(bearing M - a*(π/n)) := by
    rcases hi with h'|h'
    · refine ⟨j-i,?_⟩
      rw [Int.cast_sub]
      cases s <;> simp [atWall,oriented] at h'
      · right;linarith
      · left;linarith
    · refine ⟨i-j,?_⟩
      rw [Int.cast_sub]
      cases s <;> simp [atWall,oriented] at h'
      · left;linarith
      · right;linarith
  obtain ⟨a,ha⟩ := he
  exact ⟨M,⟨a,v,ha,by rw [hl],by rw [hl]⟩,hm⟩

theorem CutTable.recut (H : CutTable n K) (hn : 5 ≤ n) : Recut n K := by
  intro L x y ht _ hf _ _
  obtain ⟨j,v,hv,rfl,rfl⟩ := hf
  obtain ⟨s,hs⟩ : ∃ s, atWall n j s v = bearing L := by
    rcases hv with hv|hv
    · exact ⟨true,by simp [atWall,oriented,hv]⟩
    · exact ⟨false,by simp [atWall,oriented,hv]⟩
  have hp : Projected n K (atWall n j s v) (L.length 0) :=
    .inr ⟨L,ht,rfl,by rw [hs];rfl⟩
  obtain ⟨w,l,h,hw⟩ := H.down hp 1
  have hx : dx w l = dx v (L.length 0) := by simpa using h.hor
  have hy : dy w l = dy v (L.length 0) - Twist.c n * dx v (L.length 0) := by
    simpa [sub_eq_add_neg] using h.ver
  have hh := hw.framed hn
  rw [hx,hy] at hh
  exact hh

namespace Core.Layout
variable [NeZero r] (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (S : Selection n (canonical h₅).available (Fin m))

theorem physical_recovery (H : CutTable n K) (hf : S.F = T.sample h₅ h₆) (hm : 3 ≤ m) (hK : Regular n K)
    (ht : S.checked) (p : Fin r → Piece n)
    (hp : ∀ j, ∀ q ∈ (p j).start :: (p j).rest, Trajectory K q 0)
    (hj : ∀ j, (p (j-1)).finish = (p j).start.start)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ m) :
    r = m ∧ (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin r), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ (O : Order n r (Fin m)) (h : O.legal S.F) (hr : 3 ≤ r),
      (O.instantiate h₅ hr S h).legs = (fun j => (p j).start) ∧
      ∀ D : Order n r (Fin m), (∀ j, Copy (S.leg (D.lab j)) (p j).start
          (D.symm (D.lab j)) (D.rev (D.lab j))) → D.lab = O.lab := by
  refine T.recover h₅ h₆ S hf hm hK ht p (fun j => hp j _ (List.mem_cons_self ..))
    ?_ (fun j q hq => canonical_trajectory h₅ hK (H.recut h₅) (hp j q hq)) hj hs hc
  intro i M hM
  rw [hf]
  exact T.every_test h₅ h₆ H hK i (S.pos i) (hf ▸ S.iso i) hM

end Core.Layout
end Polygon.Transfer.Shear

