import Polygon.OrbitStageCode

/-! # Reading a stationary label tuple, including a limiting seam -/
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

open Shear Shear.Billiard CornerRate
variable {e : Fin (S.degree+1) → Fin n} {u : Fin (S.degree+1) → Letter}

lemma sampled_direct (h₅ : 5 ≤ n) (hℓ : 0 < ℓ)
    (h : Encoded P ℓ S e u X) (i : Fin (S.degree+1)) (hi : u i ≠ 0) :
    i ∈ directSet e (elapsed P S) X ∧ (ray (u i)) ∈ (beams e (elapsed P S) X i).images := by
  have H := (normal_data hn hR).self_of_nhds
  have hx (p : Fin (S.degree+1)) := (h.1 p).1
  have hr (p : Fin (S.degree+1)) : 0 < ‖centerFrame 0 (e i) (X p)‖ := by
    rw [point_lens]
    exact (half_pos hℓ).trans_le ((h.1 p).2 _)
  have he := h.2.1 i
  rw [Exact,if_neg hi,target,if_neg hi] at he
  let b := ray (u i)
  let q := readings (e i) (X (previous i)) (X i) 0 b.1
  have hv : visible q b.2 := he.1.trans_lt (sub_lt_self _ (H.gap _).1)
  have ht : distanceAt q b.2 = elapsed P S i :=
    (closed_distance H (e i) (obtuse_zero h₅ _) (hx _) (hx _)
      (norm_pos_iff.mp (hr _)) (norm_pos_iff.mp (hr _)) hv.le).trans he.2
  have hu : distanceAt q b.2 < q.2.1 + q.2.2 :=
    Cone.image_short (hr _) (hr _) hv
  rw [ht] at hu
  change elapsed P S i < ‖centerFrame 0 (e i) (X (previous i))‖ +
    ‖centerFrame 0 (e i) (X i)‖ at hu
  rw [point_lens,point_lens] at hu
  exact ⟨(mem_directSet _ _ _ _).mpr hu.ne',
    Finset.mem_sigma.mpr ⟨Finset.mem_univ _,(mem_arrivals
      (x:=q) (sub_pos.mpr (H.gap _).2) _).mpr ⟨hv,ht⟩⟩⟩


theorem Encoded.stationary (h₅ : 5 ≤ n) (hℓ : 0 < ℓ)
    (h : Encoded P ℓ S e u X) :
    ∃ l, ∃ hl : l ∈ sheets e (elapsed P S) X, ¬ (plan _ _ _ hl).Varies R := by
  have hcut (i) : i ∈ directSet e (elapsed P S) X ↔ u i ≠ 0 := by
    refine ⟨fun ha hi => ?_,fun hi => (sampled_direct h₅ hℓ h i hi).1⟩
    have hh := h.2.1 i
    rw [Exact,if_pos hi] at hh
    exact (mem_directSet _ _ _ i).mp ha hh
  let l := ray ∘ u
  have hl : l ∈ sheets e (elapsed P S) X := by
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : u i = 0
    · simp [Beam.labels,hcut,l,hi,ray]
    simp only [Beam.labels,hcut,if_pos hi]
    exact (sampled_direct h₅ hℓ h i hi).2
  refine ⟨l,hl,?_⟩
  let C := plan _ _ _ hl
  have h1 (i) : C.before i = source (e i) (u i) (X (previous i)) := by
    simp [C,CornerPlan.before,source,CornerPlan.plan,developments,hcut,l]
  have h2 (i) : C.after i = target (e (i+1)) (u (i+1)) (X (i+1)) := by
    simp [C,CornerPlan.after,target,CornerPlan.plan,developments,hcut,l]
  rintro ⟨i,d,_,hvar⟩
  apply hvar
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with t
  change broken (C.before i) (C.after i) (X i + (0:ℝ) • d) ≤
    broken (C.before i) (C.after i) (X i + t • d)
  rw [zero_smul,add_zero,h1,h2,broken,broken]
  exact (h.2.2 i).symm.le.trans (by rw [dist_comm (X i + t • d)]; exact dist_triangle _ _ _)

end Stage
end Polygon.Transfer.NormalForm.Sectors
