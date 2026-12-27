import Polygon.OrbitHexWindowExactPhysical
import Polygon.OrbitHexWindowExactEntry
import Polygon.OrbitWordParamConeInterior

/-! # Endpoint angles, reflected words and nonzero weight at a physical visit -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Set OrbitMark Physical Transfer Transfer.Shear Transfer.Shear.Billiard
open Transfer.Shear.Axis Transfer.Ray
variable {K : Body} {L : Leg 6}

theorem trajectory_enters (hK : Regular 6 K) (ht : Trajectory K L 0) : Enters L := by
  have hn : 5 ≤ 6 := by decide
  have hw : wedge 6 < π := by rw [wedge]; exact sub_lt_self _ (by positivity)
  have ha := trajectory_angle hK ht
  have hs := Real.sin_pos_of_pos_of_lt_pi (wedge_pos hn) hw
  have hu := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha.2) ((sub_lt_self _ ha.1).trans hw)
  have hv := Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans hw)
  have hl : 0 < L.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr L.nonzero)
  refine ⟨L.length 0 * (sin (wedge 6 - Axis.bearing L) / sin (wedge 6)),
    L.length 0 * (sin (Axis.bearing L) / sin (wedge 6)),by positivity,by positivity,?_⟩
  have hb : back L.start = turn (wedge 6) (side L.start) := by
    rw [side_back hn,back,side,sub_add_cancel,neg_sub]
  rw [launch_vector hn hK ht,hb,turn,turn,rot_apply,rot_apply,sin_sub,smul_add,
    smul_add,smul_smul,smul_smul,smul_smul,smul_smul,←add_assoc,←add_smul]
  congr 2 <;> field_simp
  ring

end Polygon.Hexagon.Packet

namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open Hexagon Hexagon.Packet Hexagon.Physical
variable {k : ℕ} {K : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin 6}
    {T : Fin (k+1) → ℝ} {j : Fin 12} {C : CornerPlan e T X}

structure HexRealization (hc : C.cuts.card = 3) (K : Body) (j : Fin 12)
    (D : Circuit 6 3) (w : Fin 3 → List (Fin 6)) : Prop where
  physical : ∀ i, Trajectory K (D.legs i) 0
  enters : ∀ i, BothEnds (D.legs i)
  launches : ∀ i, ∃ o g t, (D.legs i).length 0 = Hexagon.Packet.segment j t ∧
      Launch (D.legs i) (Physical.place g (Physical.legs (trials_pos j) o t))
  bounded : ∀ i, (w i).length + 1 ≤ 3*(1 + between hc i + 1)
  exact : ∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
    (w i) (D.legs i)
  motion : totalLength D.legs = ArmRecord.phaseLength (label hc) w
  weight : D.W = flux hc w
  nonzero : flux hc w ≠ 0
  angles : ∀ i, StrictFront (e (atSlot hc i)) (X (previous (atSlot hc i))) (X (atSlot hc i))
    (alpha D.legs i) (betaRay D.legs i)

theorem hex_realization (hK : Regular 6 K) (h : C.Located K) (hv : ¬C.Varies K)
    (hc : C.cuts.card = 3) (f : Equiv.Perm (Fin 3))
    (hf : ∀ i, length hc (f i) = Hexagon.Packet.segment j i) :
    ∃ D w, HexRealization hc K j D w := by
  obtain ⟨D,ha,ht⟩ := hex_circuit hK h hv hc f hf
  have H := regular (by decide : 3 ≤ 6) hK
  have G := (Tail.Fan.normal_data (by decide : 3 ≤ 6) hK).self_of_nhds
  rw [regular_zero _ hK] at G
  choose w hw hr using fun i => (arc hc h hv i).record H G
  have he (i) := (hr i).exact_arm H (ht i).1 (ha.origin i) (ha.target i) (ha.time i) (ha.outward i)
  have hu := visits (D:=D) (by decide) G hc h he
  have hW := measured (D:=D) he hu
  refine ⟨D,w,fun i => (ht i).1,?_,?_,hw,he,
    (ArmRecord.observations (D:=D) he).1,hW,hW ▸ D.W_ne (by decide),hu⟩
  · intro i
    exact ⟨trajectory_enters hK (ht i).1,trajectory_enters hK (ht i).2⟩
  intro i
  have hl : (D.legs i).length 0 = Hexagon.Packet.segment j (f.symm i) := by
    rw [ha.time,←hf,Equiv.apply_symm_apply]
  obtain ⟨o,g,hg⟩ := identify_launch j (f.symm i) (trajectory_enters hK (ht i).1) hl
  exact ⟨o,g,_,hl,hg⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

