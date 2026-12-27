import Polygon.OrbitSpatialSlotRapid

/-! # Exclusion and localization for a schedule of unequal times -/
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

variable {S : Window.Schedule (P.n+1)} {Z : Slab} {η : ℝ}

def ShortPair (Z : Slab) (η : ℝ) :=
  Y.ε < η ∧ P.t-η < Y.W.lo ∧ Y.W.hi < P.t+η ∧
    P.t+P.t-η < Z.lo ∧ Z.hi < P.t+P.t+η

lemma away_center (hε : 4*Y.ε ≤ r) {j : Fin Y.A.count} (hj : ¬ Y.nearTip r j) :
    Y.A.c j ∈ outerRegion N (body hn hR 0) r := by
  refine ⟨interior_subset (Y.fine.centers _),fun i => ?_⟩
  unfold nearTip at hj
  push Not at hj
  obtain ⟨y,hy,h⟩ := hj
  linarith [h i,Metric.mem_closedBall.mp (Y.fine.support j hy),dist_triangle y (Y.A.c j) (tip i),
    Y.positive]

theorem exclude_slot (hp : Y.ShortPair Z η) (w : Y.SlotWord S)
    (H : TimedExclude (Y.A.edge ∘ w) (fun i => (S.label i).instant P.t) η (Y.A.c ∘ w)) :
    Y.slotMiss Z S w := by
  obtain ⟨i,U,hh,hu⟩ := H
  refine ⟨i,U,?_,?_⟩
  · obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hp
    by_cases he : (S.label i).width = 1
    · simp only [TimeSlot.instant,TimeSlot.aperture,he,if_true] at hh ⊢
      exact hh Y.W h₁ h₂
    simp only [TimeSlot.instant,TimeSlot.aperture,if_neg he] at hh ⊢
    exact hh Z h₃ h₄
  · filter_upwards [hu] with p h x hx y hy
    have he : Y.A.prior w i = Y.A.supports (w (previous i)) := by
      refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Layout.prior,previous,predecessor,Fin.cases_succ,Fin.cases_zero]
    rw [he] at hx
    exact h x (Metric.closedBall_subset_closedBall hp.1.le (Y.fine.support _ hx))
      y (Metric.closedBall_subset_closedBall hp.1.le (Y.fine.support _ hy))

end Mesh
end Polygon.Transfer.NormalForm.Sectors
