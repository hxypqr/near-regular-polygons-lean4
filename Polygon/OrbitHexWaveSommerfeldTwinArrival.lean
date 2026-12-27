import Polygon.OrbitHexWaveSommerfeldTwinWindow

/-! For short schedules the simultaneous gate is available at every
two consecutive tip legs of every reference sheet. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

namespace CornerPlan
variable {k : ℕ} {e : Fin (k+1) → Fin N} {T : Fin (k+1) → ℝ}
    {V : Fin (k+1) → Plane} {F : CornerPlan e T V} {j : Fin (k+1)}

theorem twin_gate (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    (hoff : ∀ j, ∀ a : Fin N, V j ≠ tip a) (ht : ∀ i, T i < 1/2)
    (hi : j ∉ directSet e T V) (hj : j+1 ∉ directSet e T V) :
    ∀ᶠ d : ℝ in 𝓝 0, Beam.TwinWindow hn hR (beams e T V j) (beams e T V (j+1)) d := by
  have hu : cornerTime 0 (e j) (V (previous j)) (V j) = T j :=
    not_not.mp ((mem_directSet _ _ _ _).not.mp hi)
  have hv : cornerTime 0 (e (j+1)) (V (previous (j+1))) (V (j+1)) = T (j+1) :=
    not_not.mp ((mem_directSet _ _ _ _).not.mp hj)
  rw [cornerTime,add_comm] at hu
  rw [cornerTime,previous_next] at hv
  have h₀ : dist (V j) (point (e j+1) 0) < 1/2 :=
    (le_add_of_nonneg_right dist_nonneg).trans_lt (hu.trans_lt (ht j))
  have h₁ : dist (V j) (point (e (j+1)+1) 0) < 1/2 :=
    (le_add_of_nonneg_right dist_nonneg).trans_lt (hv.trans_lt (ht (j+1)))
  have he : e j = e (j+1) := by
    refine add_right_cancel (show e j+1 = e (j+1)+1 from short_tip_injective hn ?_)
    refine (dist_triangle _ (V j) _).trans_lt ?_
    rw [dist_comm (tip _)]
    unfold tip
    linarith
  rw [← he] at hv
  exact Beam.twin_window (A:=beams e T V j) (B:=beams e T V (j+1)) h₅ hn hR he
    (hoff j _) (hoff (previous j) _) (hoff (j+1) _) hu hv h₀

def TwinControl (hn : 3 ≤ N) (hR : Regular N R) (e : Fin (k+1) → Fin N)
    (T : Fin (k+1) → ℝ) (V : Fin (k+1) → Plane) (d : ℝ) : Prop :=
  ∀ j, j ∉ directSet e T V → j+1 ∉ directSet e T V →
    Beam.TwinWindow hn hR (beams e T V j) (beams e T V (j+1)) d

end CornerPlan

theorem Reference.twin_control (h₅ : 5 ≤ N) (hr : 0 < r) (ht : P.t+P.t < 1/2)
    {e : Fin (S.degree+1) → Fin N} (h : Reference P r S e X) :
    ∀ᶠ d : ℝ in 𝓝 0, CornerPlan.TwinControl hn hR e (elapsed P S) X d := by
  have hoff (i : Fin (S.degree+1)) (j : Fin N) : X i ≠ tip j :=
    dist_pos.mp ((half_pos hr).trans_le ((h.1 i).2 j))
  have hT (j : Fin (S.degree+1)) : elapsed P S j < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  unfold CornerPlan.TwinControl
  apply eventually_all.mpr
  intro j
  by_cases hi : j ∉ CornerPlan.directSet e (elapsed P S) X
  · by_cases hj : j+1 ∉ CornerPlan.directSet e (elapsed P S) X
    · exact (CornerPlan.twin_gate h₅ hn hR hoff hT hi hj).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ _ h => (hj h).elim
  exact Eventually.of_forall fun _ h => (hi h).elim

end Polygon.Transfer.NormalForm.Sectors

