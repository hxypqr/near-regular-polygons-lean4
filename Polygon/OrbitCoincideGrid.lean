import Polygon.OrbitStageTracking

/-! # Fine synchronized observations separate translated periodic curves -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

variable [Fact (0 < L)]

def Separates (P : Subdivision hn hR L) (F : Fin k → AddCircle L → Plane) : Prop :=
  ∀ {E : Finset (Fin (P.n+1))} {S : Window.Schedule (P.n+1)} (A : Synced E S)
    (i j : Fin k) (x y : AddCircle L),
      (∀ l, F i (x + ↑(((A.sites l).val.val:ℝ)*P.t)) = F j (y + ↑(((A.sites l).val.val:ℝ)*P.t))) →
        ∀ u, F i (x+u) = F j (y+u)

variable {E : Finset (Fin (P.n+1))}
omit [Fact (0 < L)] in
lemma sample_near (A : Synced E S) {v : ℝ} (hv : v ∈ Icc 0 L) :
    ∃ i, |((A.sites i).val.val : ℝ)*P.t - v| ≤ P.t+P.t := by
  let B := Finset.univ.filter (fun i => v ≤ finish P S 0 i)
  have hB : B.Nonempty := ⟨Fin.last S.degree,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [finish_last,zero_add]; exact hv.2⟩⟩
  let i := B.min' hB
  have hl : v ≤ finish P S 0 i := (Finset.mem_filter.mp (B.min'_mem _)).2
  have hu : finish P S 0 i - elapsed P S i ≤ v := by
    have h : ∀ j : Fin (S.degree+1), j < i → finish P S 0 j < v := by
      intro j hj
      exact lt_of_not_ge fun ha => not_le.mpr hj (B.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
    clear hl
    generalize i = l at *
    cases l using Fin.cases with
    | zero => rw [finish_zero]; exact hv.1
    | succ j => rw [finish_next]; exact (h j.castSucc Fin.castSucc_lt_succ).le
  have he : elapsed P S i ≤ P.t + P.t := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have ht : finish P S 0 i = ((A.sites i).val.val : ℝ)*P.t + (1+(A.offset:ℝ))*P.t := by
    rw [finish,A.register]
    push_cast
    ring
  refine ⟨i,abs_le.mpr ?_⟩
  rw [A.first] at ht
  split at ht <;> norm_num only [Nat.cast_one,Nat.cast_zero] at ht <;> constructor <;>
    linarith [P.pos]

end Stage
end Polygon.Transfer.NormalForm.Sectors
