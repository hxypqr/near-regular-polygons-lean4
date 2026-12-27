import Polygon.OrbitGramPhysical

/-! # Analytic dependence of the actual path on vertex displacement -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


lemma iso_analytic (hn : 3 ≤ N) (x y : Plane) (l : List (Fin N)) :
    ContDiffAt ℝ ω (fun q : space N × Plane × Plane => Shear.Path.iso q.1 l q.2.2)
      (0,x,y) := by
  induction l with
  | nil => exact contDiffAt_snd.snd
  | cons i w ih =>
    have hs : ContDiffAt ℝ ω (fun q : space N × Plane × Plane => movedSide i q.1)
        (0,x,y) := by
      simp_rw [movedSide_eq]
      exact contDiffAt_const.add ((OrbitMark.delta i).contDiff.contDiffAt.comp _ contDiffAt_fst)
    have hp : ContDiffAt ℝ ω (fun q : space N × Plane × Plane => point i q.1)
        (0,x,y) :=
      contDiffAt_const.add ((read i).contDiff.contDiffAt.comp _ contDiffAt_fst)
    have hv := ih.sub hp
    have hq := (contDiffAt_const (c := (2:ℝ))).mul (hs.inner ℝ hv)
    have hd : ‖movedSide i 0‖^2 ≠ 0 := by rw [movedSide_zero,side_unit hn];norm_num
    exact (hp.add ((hq.div (hs.norm_sq ℝ) hd).smul hs)).sub hv

lemma trail_analytic (hn : 3 ≤ N) {e : Bool} {j : ℤ} (h : 0 < trail i 0 x y e j) :
    ContDiffAt ℝ ω (fun q : space N × Plane × Plane => trail i q.1 q.2.1 q.2.2 e j)
      (0,x,y) := by
  unfold trail at *
  simp only [dist_eq_norm] at *
  exact ((iso_analytic hn _ _ _).sub contDiffAt_snd.fst).norm ℝ (norm_pos_iff.mp h)


lemma corner_analytic (hx : x ≠ point (i+1) 0) (hy : y ≠ point (i+1) 0) :
    ContDiffAt ℝ ω (fun q : space N × Plane × Plane =>
      cornerTime q.1 i q.2.1 q.2.2) (0,x,y) := by
  have hp : ContDiffAt ℝ ω (fun q : space N × Plane × Plane => point (i+1) q.1)
      (0,x,y) :=
    contDiffAt_const.add ((read (i+1)).contDiff.contDiffAt.comp _ contDiffAt_fst)
  simp only [cornerTime,dist_eq_norm]
  exact ((contDiffAt_snd.fst.sub hp).norm ℝ (sub_ne_zero.mpr hx)).add
    ((contDiffAt_snd.snd.sub hp).norm ℝ (sub_ne_zero.mpr hy))

open Longitudinal CornerPlan
variable {k : ℕ} {R : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin N}
    {T : Samples k} {G : CornerPlan e T X}

theorem CornerPlan.Located.analytic_gap (H : G.Located R) (hn : 3 ≤ N) (i : Fin (k+1)) :
    ContDiffAt ℝ ω (fun q : space N × Plane × Plane =>
      Beam.pathLength (beams e T X) G.cutsᶜ q.1 G.image i q.2.1 q.2.2)
      (0,X (previous i),X i) := by
  by_cases hi : i ∈ G.cuts
  · simp only [Beam.pathLength,Finset.mem_compl,hi,not_true_eq_false,if_false,beams]
    exact corner_analytic (H.off _ _) (H.off _ _)
  simp only [Beam.pathLength,Finset.mem_compl,hi,not_false_eq_true,if_true,beams]
  apply trail_analytic hn
  exact ((H.link i hi).forget.data.1).trans_eq (H.direct_time i hi).symm

end Polygon.Transfer.NormalForm.Sectors

