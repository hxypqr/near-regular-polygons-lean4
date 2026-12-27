import Polygon.OrbitSpatialSpaced
import Polygon.OrbitSpatialPartition

/-! # Partition the complete word sum by the set of visits to the corner masks -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

open scoped Classical
def visits (r : ℝ) (w : Y.Word) := Finset.univ.filter fun i => Y.nearTip r (w i)

lemma mem_visits (r : ℝ) (w : Y.Word) (i : Fin (P.n+1)) :
    i ∈ Y.visits r w ↔ Y.nearTip r (w i) := by simp [visits]

lemma visits_iff (r : ℝ) (w : Y.Word) :
    Y.visits r w ∈ isolatedSets P.n ↔ Y.Spaced r w := by
  simp [isolatedSets,Isolated,Spaced,mem_visits]

def selectMask (r : ℝ) (S : Finset (Fin (P.n+1))) (i : Fin (P.n+1))
    (j : Fin Y.A.count) : ℂ := if i ∈ S ↔ Y.nearTip r j then 1 else 0

theorem select_prod (r : ℝ) (S : Finset (Fin (P.n+1))) (w : Y.Word) :
    ∏ i, Y.selectMask r S i (w i) = if S = Y.visits r w then 1 else 0 := by
  split
  · subst S
    exact Finset.prod_eq_one fun i _ => if_pos (Y.mem_visits r w i)
  next h =>
    have he : ∃ i, ¬ (i ∈ S ↔ Y.nearTip r (w i)) := by
      by_contra! hh
      exact h (Finset.ext fun i => (hh i).trans (Y.mem_visits r w i).symm)
    obtain ⟨i,hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem select_sum (r : ℝ) (f : Y.Word → ℂ) :
    (∑ w ∈ Y.spacedWords r, f w) =
      ∑ S ∈ isolatedSets P.n, ∑ w : Y.Word, (∏ i, Y.selectMask r S i (w i)) * f w := by
  rw [Finset.sum_comm (s:=isolatedSets P.n)]
  unfold spacedWords
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro w _
  simp only [Y.select_prod,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Y.visits_iff]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
