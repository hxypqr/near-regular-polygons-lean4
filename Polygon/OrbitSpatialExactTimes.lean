import Polygon.OrbitSpatialExactIntegral

/-! # Reference times and a common lower cutoff for direct distances -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

open CornerPlan Metric
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image} {r d : ℝ}

theorem Reference.lengths_eq (h₅ : 5 ≤ N) (hr : 0 < r)
    (H : Reference P r S e X) (hl : l ∈ sheets e (elapsed P S) X)
    (i : Fin (S.degree+1)) :
    Beam.pathLength (beams e (elapsed P S) X) (directSet e (elapsed P S) X) 0 l i
      (X (previous i)) (X i) = elapsed P S i := by
  unfold Beam.pathLength
  split
  next hi =>
    have ht (j : Fin (S.degree+1)) (v : Fin N) : X j ≠ point v 0 :=
      dist_pos.mp ((half_pos hr).trans_le ((H.1 j).2 v))
    have ho : (beams e (elapsed P S) X i).Ordinary :=
      ⟨ht _ _,ht _ _,elapsed_pos S i,(mem_directSet _ _ _ _).mp hi⟩
    exact Beam.pulse_time _ h₅ (normal_data hn hR).self_of_nhds ho (H.1 _).1 (H.1 _).1
      (l:=l i) (by simpa only [Beam.labels,if_pos hi] using Fintype.mem_piFinset.mp hl i)
  next hi => exact not_not.mp ((mem_directSet _ _ _ i).not.mp hi)

theorem Reference.direct_bounds (h₅ : 5 ≤ N) (hr : 0 < r)
    (H : Reference P r S e X) (hl : l ∈ sheets e (elapsed P S) X) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ z in 𝓝 (0:space N), ∀ v ∈ closedBall X (P.t/8), ∀ i ∈ J,
      Beam.pathLength (beams e (elapsed P S) X) J z l i (v (previous i)) (v i) ∈
        Icc (P.t/2) (3*P.t) := by
  intro J
  have hh : ∀ᶠ z in 𝓝 (0:space N), ∀ i ∈ J, ∀ v ∈ closedBall X (P.t/8),
      Beam.pathLength (beams e (elapsed P S) X) J z l i (v (previous i)) (v i) ∈
        Icc (P.t/2) (3*P.t) := by
    rw [eventually_all_finset]
    intro i hi
    have ht := H.lengths_eq h₅ hr hl i
    rw [Beam.pathLength,if_pos hi] at ht
    let a := X (previous i)
    let b := X i
    let E := fun z => Shear.Path.iso z (developments e l i)
    have he : dist (E 0 b) a = elapsed P S i := ht
    have hc : ContinuousAt (fun z => E z b) (0:space N) :=
      (iso_joint hn a b (developments e l i)).continuousAt.comp
        (f:=fun z : space N => (z,a,b)) (by fun_prop)
    have hp := P.pos
    have hl' : P.t ≤ elapsed P S i := by unfold elapsed TimeSlot.instant;split <;> linarith
    have hu : elapsed P S i ≤ 2*P.t := by unfold elapsed TimeSlot.instant;split <;> linarith
    filter_upwards [hc.eventually (ball_mem_nhds (E 0 b) (show 0 < P.t/8 by positivity))] with z hz v hv
    have h₁ : dist (v (previous i)) a ≤ P.t/8 :=
      (dist_le_pi_dist v X (previous i)).trans (mem_closedBall.mp hv)
    have h₂ : dist (E z (v i)) (E 0 b) ≤ P.t/4 := by
      refine (dist_triangle _ (E z b) _).trans ?_
      rw [IsometryEquiv.dist_eq]
      linarith [(dist_le_pi_dist v X i).trans (mem_closedBall.mp hv),mem_ball.mp hz]
    rw [Beam.pathLength,if_pos hi]
    change dist (E z (v i)) (v (previous i)) ∈ _
    constructor
    · have h₃ := dist_triangle (E 0 b) (E z (v i)) a
      rw [dist_comm (E 0 b) (E z (v i))] at h₃
      linarith [dist_triangle (E z (v i)) (v (previous i)) a]
    · have h₃ := dist_triangle (E 0 b) a (v (previous i))
      rw [dist_comm a] at h₃
      linarith [dist_triangle (E z (v i)) (E 0 b) (v (previous i))]
  exact hh.mono fun _ hz v hv i hi => hz i hi v hv

theorem Mesh.reference_phase (h₅ : 5 ≤ N) (hr : 0 < r)
    (H : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X) (Q : Fin (S.degree+1) → ℝ) :
    Y.slotPhase S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) l 0 (X,Q) = 0 := by
  simp only [slotPhase,Beam.action,H.lengths_eq h₅ hr hl,sub_self,mul_zero,Finset.sum_const_zero]

end Polygon.Transfer.NormalForm.Sectors
