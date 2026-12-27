import Polygon.OrbitDensityBox
import Polygon.OrbitDensityReadout

/-! # Neighborhoods supporting the free symbol and its axis data -/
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
variable (c : Y.Center)
open Mobile Metric

def Good (U : c.Box) (v : CycleSpace c.S.degree) : Prop :=
  c.F.symm v ∈ U.K ∧ c.A.Spaced (c.F.symm v).1.1 ∧ c.Room v ∧
    (∀ i, 0 < v.2 i) ∧
    ∀ i ∈ c.J, P.t/2 < trail (Y.A.edge (c.w i)) 0 (v.1 (previous i)) (v.1 i)
      (c.l i).1 (c.l i).2

lemma room_near (h : c.Room (c.V,c.p)) :
    ∀ᶠ v in 𝓝 (c.V,c.p), c.Room v := by
  unfold Room
  rw [eventually_all_finset]
  intro i hi
  refine Eventually.and ?_ ?_
  · exact ((continuous_apply (previous i)).comp continuous_fst |>.tendsto _).eventually
      (isOpen_interior.mem_nhds (h i hi).1)
  · exact ((continuous_apply i).comp continuous_fst |>.tendsto _).eventually
      (isOpen_interior.mem_nhds (h i hi).2)

lemma direct_near {i : Fin (c.S.degree+1)} (hi : i ∈ c.J) :
    ∀ᶠ v in 𝓝 (c.V,c.p), P.t/2 < trail (Y.A.edge (c.w i)) 0
      (v.1 (previous i)) (v.1 i) (c.l i).1 (c.l i).2 := by
  let v := c.V
  let j := Y.A.edge (c.w i)
  have he : trail j 0 (v (previous i)) (v i) (c.l i).1 (c.l i).2 = elapsed P c.S i :=
    c.located.direct_time i (Finset.mem_compl.mp hi)
  have ht : P.t/2 < elapsed P c.S i := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hu := (trail_smooth hn (he.symm ▸ elapsed_pos c.S i :
    0 < trail j 0 (v (previous i)) (v i) (c.l i).1 (c.l i).2)).continuousAt
  let f := fun y : CycleSpace c.S.degree => ((0:space N),y.1 (previous i),y.1 i)
  have hf : Continuous f := by unfold f;fun_prop
  exact (hf.tendsto (c.V,c.p)).eventually (hu.eventually (eventually_gt_nhds (ht.trans_eq he.symm)))

theorem good_near (U : c.Box) (h : c.Room (c.V,c.p)) :
    ∀ᶠ v in 𝓝 (c.V,c.p), c.Good U v := by
  have hp : ∀ᶠ v in 𝓝 (c.V,c.p), ∀ i, 0 < v.2 i :=
    eventually_all.mpr fun i => ((continuous_apply i |>.comp continuous_snd).tendsto _).eventually
      (eventually_gt_nhds (c.pos i))
  have hd := (eventually_all_finset c.J).mpr (fun i hi => c.direct_near hi)
  filter_upwards [c.box_near U,c.room_near h,hp,hd] with v hv hs hp' hd'
  exact ⟨hv.1,hv.2,hs,hp',hd'⟩

theorem Good.sites {c : Y.Center} {U : c.Box} {v : CycleSpace c.S.degree}
    (h : c.Good U v) (ht : c.Touch v.1) (V : Y.SeriesBundle Z c.S c.w c.J) :
    ∀ i, Y.ClosedSite Z c.S c.w c.J V c.l 0 i (v.1 (previous i)) (v.1 i) := by
  intro i
  by_cases hi : i ∈ c.J
  · rw [ClosedSite,dif_pos hi]
    exact (h.2.2.2.2 i hi).le
  rw [ClosedSite,dif_neg hi]
  have hm : i ∈ c.A.cuts := by simpa only [Center.J,Finset.mem_compl,not_not] using hi
  have hG := (normal_data hn hR).self_of_nhds
  rw [Shear.regular_zero hn hR] at hG
  exact subset_closure ⟨⟨Metric.mem_closedBall_self (V i hi).pos.le,ht i hm⟩,
    siteScene_inside hG (h.2.2.1 i hm).1 (h.2.2.1 i hm).2⟩

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
