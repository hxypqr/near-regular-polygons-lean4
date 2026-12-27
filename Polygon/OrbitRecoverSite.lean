import Polygon.OrbitRecoverArm
import Polygon.OrbitRecoverSuffix

/-! # Every marked site is an actual visit at the specified physical time -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical Fin.CommRing
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}
open Shear Shear.Billiard Ray
open HexCurve (glue)

namespace CornerPlan.Join
open CutOrder
variable {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {X : Fin (k+1) → Plane}
    {G : CornerPlan e T X} (J : G.Join) {r : ℕ} [NeZero r] (hc : G.cuts.card = r)
    {M : Leg n} {f : ℝ → Plane}

theorem sample (hn : 3 ≤ n) (hR : Regular n R) (H : G.Located R) (hy : G.Visible)
    (i : Fin r) (ha : ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i)
      (length hc i) (J.arm hc i) M) (hf : FamilyCurve.Along R M f)
    (d : ℕ) (hd : d ≤ between hc i) :
    let j := atSlot hc i
    let s := radial e X j + segmentTime T j d
    s ∈ Icc 0 (M.length 0) ∧ f s = X (j+(d:Fin (k+1))) := by
  let j := atSlot hc i
  let s := radial e X j + segmentTime T j d
  have h := regular hn hR
  have ht := J.along H j (marked hc i) d (fun d' hd' => no_intermediate hc i d' (by omega))
  have h₁ := J.route_contacts H h hy j d (fun d' hd' => no_intermediate hc i d' (by omega))
  obtain ⟨l,t,he,hs,h₂⟩ := J.split_at H h hy hc i d hd
  have h₃ : Path.iso 0 (J.route j d ++ l) (tip M.finish) - tip M.start = outgoing M := by
    rw [show J.route j d ++ l = _ from he.symm,ha.finish,ha.start]
    change Path.iso 0 (J.arm hc i) (point _ 0) - point _ 0 = _
    rw [(J.straight_arm hc H i).endpoint,line,add_sub_cancel_left,ha.departure]
  rw [← show M.start = e j+1 from ha.start] at h₁
  rw [←ha.finish] at h₂
  obtain ⟨u,v,hu,hx⟩ := hf.reduced hn hR h₁ h₂ (ha.time.trans hs) h₃
  refine hf.through hn hR (H.inside _) hu ?_
  have hp : 0 < M.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr M.nonzero)
  rw [hx,ht.endpoint,ha.start,ha.departure,←ha.time,line,line,smul_smul,div_mul_cancel₀ _ hp.ne']
  rw [entering,before,if_pos (marked hc i)]
  rfl

end CornerPlan.Join
end Polygon.Transfer.NormalForm.Sectors
