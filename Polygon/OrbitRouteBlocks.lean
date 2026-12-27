import Polygon.OrbitRoutePartition
import Polygon.OrbitRouteIsolation

/-! # Grouping cyclic chains at any prescribed set of joints

Every joint omitted from the cut set must be geometric. Durations
and physical membership are preserved, as is cyclic closure. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Grouped
open Shear Shear.Billiard CutOrder
open scoped Fin.CommRing
variable {n r m : ℕ} [NeZero n] [NeZero r] [NeZero m] {K : Body}
    (M : Fin r → Leg n) {s : Finset (Fin r)} (hs : s.card = m)

/-- Legs after the first, before the next cut. -/
def tail (j : Fin r) : ℕ → List (Leg n)
  | 0 => []
  | d+1 => M (j+1) :: tail (j+1) d

lemma tail_end (j : Fin r) (d : ℕ) :
    (tail M j d).getLast?.getD (M j) = M (j + (Nat.cast d:Fin r)) := by
  induction d generalizing j with
  | zero => simp [tail]
  | succ d ih =>
    rw [tail,show j+(Nat.cast (d+1):Fin r) = j+1+Nat.cast d by rw [Nat.cast_succ]; abel]
    rw [← ih (j+1)]
    cases tail M (j+1) d <;> rfl

lemma tail_time (j : Fin r) (d : ℕ) :
    total (M j) (tail M j d) =
      ∑ t ∈ Finset.range (d+1), (M (j+(Nat.cast t:Fin r))).length 0 := by
  induction d generalizing j with
  | zero => simp [total,tail]
  | succ d ih =>
    have he : total (M j) (tail M j (d+1)) =
        (M j).length 0 + total (M (j+1)) (tail M (j+1) d) := by
      simp only [total,tail,List.map_cons,List.sum_cons]
    rw [he,ih,Finset.sum_range_succ' (n:=d+1)]
    simp only [Nat.cast_zero,add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_succ,add_right_comm,add_assoc]

lemma follows (hj : ∀ j, (M j).finish = (M (j+1)).start)
    (i : Fin r) (d : ℕ)
    (hg : ∀ j < d, Geometric (M (i+(Nat.cast j:Fin r))) (M (i+(Nat.cast j:Fin r)+1))) :
    Chain (M i) (tail M i d) := by
  induction d generalizing i with
  | zero => trivial
  | succ d ih =>
    refine ⟨hj i,by simpa using hg 0 (Nat.succ_pos _),ih (i+1) ?_⟩
    intro j hj
    have he := hg (j+1) (Nat.succ_lt_succ hj)
    rw [Nat.cast_succ,show i+(Nat.cast j+1:Fin r) = i+1+Nat.cast j by abel] at he
    exact he

lemma physical (hp : ∀ i, PhysicalLeg K (M i) 0) (i : Fin r) (d : ℕ) :
    ∀ p ∈ M i :: tail M i d, PhysicalLeg K p 0 := by
  induction d generalizing i with
  | zero => simpa [tail] using hp i
  | succ d ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl|hh
    · exact hp _
    exact ih _ p hh

def blocks (hj : ∀ j, (M j).finish = (M (j+1)).start)
    (hg : ∀ j ∉ s, Geometric (M (j-1)) (M j)) (i : Fin m) : Piece n where
  start := M (atSlot hs i)
  rest := tail M (atSlot hs i) (between hs i)
  straight := follows M hj _ _ (fun j hj => by
    simpa only [add_sub_cancel_right] using hg _ (no_intermediate hs i j hj))

variable (hj : ∀ j, (M j).finish = (M (j+1)).start)
    (hg : ∀ j ∉ s, Geometric (M (j-1)) (M j))

lemma time (i : Fin m) :
    (blocks M hs hj hg i).len = charge hs (fun j => (M (j-1)).length 0) i := by
  simp only [Piece.len,blocks,tail_time,charge,add_sub_cancel_right]

theorem duration :
    ∑ i, (blocks M hs hj hg i).len = ∑ j, (M j).length 0 := by
  simp only [time,partition]
  exact Equiv.sum_comp (Equiv.subRight (1:Fin r)) (fun j => (M j).length 0)

theorem joins (i : Fin m) :
    (blocks M hs hj hg (i-1)).finish = (blocks M hs hj hg i).start.start := by
  simp only [Piece.finish,blocks,tail_end,hj,CutOrder.arrival,sub_add_cancel]

end Polygon.Transfer.NormalForm.Sectors.Grouped
