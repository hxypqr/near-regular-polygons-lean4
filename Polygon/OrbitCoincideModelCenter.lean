import Polygon.OrbitAxisLead
import Polygon.OrbitHexWindowExactOrder

/-! # Keep the realizing cyclic placement and every exact marked arm -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh.Center
open Real Filter Topology Longitudinal CutOrder CornerPlan MeasureTheory
open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


open scoped Fin.CommRing
variable {n r j : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {C D : Cutoff}
    (c : Y.Center) (U : c.Box)

open Shear.Axis


/-- Recover an ordered record at a marked origin, together with its entire
physical placement. A change of origin is allowed when indexing the table. -/
def Placement (B : CircuitFamily n r j) (ho : c.order = r) : Prop :=
  ∃ i, B.length i = ArmRecord.phaseLength (label ho) (c.join.arm ho) ∧
    B.W i = flux ho (c.join.arm ho) ∧
    ∃ (D : Circuit n r) (b : Fin r), (∀ v, (B.circuits i).legs v = D.legs (v+b)) ∧
      ∀ v, ExactArm (label ho v) (label ho (v+1)) (start ho v) (last ho v)
        (CornerPlan.length ho v) (c.join.arm ho v) (D.legs v)

theorem selected_placement {h₅ : 5 ≤ n} {S : Shear.Selection n (canonical h₅).available (Fin r)}
    {O : Fin j → Shear.Order n r (Fin r)} (I : IsolatedWindow h₅ hR S O)
    (hm : 3 ≤ r) (hj : 0 < j) (hg : ∀ i, (O i).legal S.F)
    (hl : L = ∑ i, S.length i) (ho : c.order = r)
    (hs : ∀ i, dist (c.V i) (Y.A.c (c.w i)) ≤ P.radius) :
    c.Placement (Shear.Order.family O S h₅ hm hj hg) ho := by
  let B := Shear.Order.family O S h₅ hm hj hg
  have h := visible_of_near (Y:=Y) (S:=c.S) (a:=c.w) h₅ c.located hs
  have hr := c.join.record ho c.located (regular hn hR) h
  obtain ⟨_,_,i,hi⟩ := I.exact_table (a:=label ho) hr
    (by rw [duration ho,elapsed_sum,hl,sub_self,abs_zero]; exact I.positive)
  have hd := (Tail.Fan.normal_data hn hR).self_of_nhds
  rw [regular_zero hn hR] at hd
  exact ⟨i,(ArmRecord.observations (D:=B.circuits i) hi).1,
    CornerPlan.measured (D:=B.circuits i) hi (CornerPlan.visits (D:=B.circuits i) h₅ hd ho c.located hi),
    B.circuits i,0,fun v => by rw [add_zero],hi⟩

open Hexagon Hexagon.Physical

theorem hex_placement {K : Body} {hn : 3 ≤ 6} {hK : Regular 6 K} {q : Fin 12}
    {P : Subdivision hn hK (baseLength (trials q))} {Y : Mesh P} (c : Y.Center)
    (hs : ∀ i, dist (c.V i) (Y.A.c (c.w i)) ≤ P.radius)
    (ho : c.order = 3) : c.Placement (Hexagon.Physical.family (trials_pos q)) ho := by
  let B := Hexagon.Physical.family (trials_pos q)
  have h₅ : 5 ≤ 6 := by decide
  obtain ⟨_,⟨f,hf,_⟩,_⟩ := hex_three (j:=q) hK (elapsed_pos c.S) (elapsed_sum c.S)
    c.located c.fixed
  obtain ⟨D,w,hd⟩ := hex_realization hK c.located c.fixed ho f hf
  obtain ⟨p,⟨hp,_⟩,_⟩ := hd.model hK (elapsed_sum c.S)
  have h := visible_of_near (Y:=Y) (S:=c.S) (a:=c.w) h₅ c.located hs
  have A := regular hn hK
  have he (i) := (c.join.record ho c.located A h i).exact_arm A
    (hd.physical i) (hd.exact i).start (hd.exact i).finish (hd.exact i).time (hd.exact i).departure
  refine ⟨p.2,?_,?_,D,p.1,?_,he⟩
  · change totalLength (B.circuits p.2).legs = _
    rw [show B.circuits p.2 = _ from hp,recenter_length]
    exact (ArmRecord.observations (D:=D) he).1
  · change (B.circuits p.2).W = _
    rw [show B.circuits p.2 = _ from hp,recenter_weight]
    exact CornerPlan.measured (D:=D) he hd.angles
  intro v
  rw [show B.circuits p.2 = _ from hp,add_comm]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Mesh.Center
