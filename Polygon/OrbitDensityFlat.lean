import Polygon.OrbitDensityPrincipal

/-! # Removing the signed extension on a flat joined chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh.Center
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
variable (c : Y.Center) (F : Mobile Y Z)

def Flat : Prop := ∀ i, c.join.word i = []

def Room (v : CycleSpace c.S.degree) : Prop :=
  ∀ i ∈ c.A.cuts, v.1 (previous i) ∈ interior R.pts ∧ v.1 i ∈ interior R.pts

lemma flat_leading (h : c.Flat) (Z : Slab) (v : CycleSpace c.S.degree) :
    c.leading Z v = Y.zeroProduct Z c.S c.w c.J c.l 0 v := by
  unfold Flat at h
  simp only [leading,Join.parity,h,List.length_nil,Finset.sum_const_zero,pow_zero,
    Complex.ofReal_one,one_mul,input,zeroProduct]
  rfl

lemma axis_eval (v : ℝ × ℝ) :
    c.F (Longitudinal.axis c.S.degree v) =
    (c.A.arriveAt (fun _ => v.1),fun _ => v.2) := by
  simp only [Center.F,Longitudinal.axis,Longitudinal.frame_apply,Pi.zero_apply,zero_smul,add_zero]
  rfl

lemma direct_bound (h : c.Flat) {v : ℝ × ℝ} (hu : c.A.Spaced (fun _ => v.1))
    {i : Fin (c.S.degree+1)} (hi : i ∈ c.J) :
    let y := c.F (Longitudinal.axis c.S.degree v)
    P.t/2 ≤ trail (Y.A.edge (c.w i)) 0 (y.1 (previous i)) (y.1 i) (c.l i).1 (c.l i).2 := by
  rw [axis_eval]
  have ht := c.located.elapsed_direct hu (Finset.mem_compl.mp hi)
  have ha : c.A.leaveAt (fun _ => v.1) (previous i) =
      c.A.arriveAt (fun _ => v.1) (previous i) := by
    unfold leaveAt arriveAt
    have hb := c.join.ray (previous i) v.1
    rw [h] at hb
    exact hb.symm
  rw [ha] at ht
  dsimp only
  change trail (Y.A.edge (c.w i)) 0 _ _ (c.l i).1 (c.l i).2 = elapsed P c.S i at ht
  rw [ht]
  unfold elapsed TimeSlot.instant
  split <;> linarith [P.pos]

lemma weight_site {u : Fin (c.S.degree+1) → Plane}
    (hnz : (F.G.layout 0).spatialWeight c.w u ≠ 0) (i : Fin (c.S.degree+1)) :
    u i ∈ Y.A.supports (c.w i) := by
  refine F.ready.self_of_nhds.support _ (subset_tsupport _ ?_)
  intro hz
  exact hnz (Finset.prod_eq_zero (Finset.mem_univ i) hz)

lemma slot_pos {v : CycleSpace c.S.degree}
    (hv : slotFrequency c.S C D v.2 ≠ 0) (i : Fin (c.S.degree+1)) : 0 < v.2 i := by
  apply ((c.S.label i).bandpass C D).band.positive_freq
  intro he
  apply hv
  unfold slotFrequency
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Cutoff.chi,he]

theorem axis_sites (h : c.Flat) (V : Y.SeriesBundle Z c.S c.w c.J)
    {v : ℝ × ℝ} (hu : c.A.Spaced (fun _ => v.1))
    (hs : c.Room (c.F (Longitudinal.axis c.S.degree v)))
    (hw : (F.G.layout 0).spatialWeight c.w (c.F (Longitudinal.axis c.S.degree v)).1 ≠ 0) :
    let y := c.F (Longitudinal.axis c.S.degree v)
    ∀ i, Y.FactorSite Z c.S c.w c.J V c.l 0 i (y.1 (previous i)) (y.1 i) := by
  intro y i
  by_cases hi : i ∈ c.J
  · rw [FactorSite,dif_pos hi]
    exact c.direct_bound h hu hi
  rw [FactorSite,dif_neg hi]
  have ht : i ∈ c.A.cuts := by simpa only [J,Finset.mem_compl,not_not] using hi
  obtain ⟨ha,hb⟩ := hs i ht
  have hG := (normal_data hn hR).self_of_nhds
  rw [Shear.regular_zero hn hR] at hG
  exact ⟨⟨Metric.mem_closedBall_self (V i hi).pos.le,c.weight_site F hw _,c.weight_site F hw _⟩,
    siteScene_inside hG ha hb⟩

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
