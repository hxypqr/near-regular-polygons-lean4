import Polygon.OrbitRecoverSite
import Polygon.OrbitRecoverVisit

/-! # Physical samples for every displacement in the folded chart -/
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
open CutOrder Coherent.Moving Unfold
variable {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {X : Fin (k+1) → Plane}
    {G : CornerPlan e T X} (J : G.Join) {r : ℕ} [NeZero r] (hc : G.cuts.card = r)
    {M : Leg n} {f : ℝ → Plane}

theorem sample_fold (hn : 3 ≤ n) (hR : Regular n R) (H : G.Located R) (hy : G.Visible)
    (i : Fin r) (ha : ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i)
      (length hc i) (J.arm hc i) M) (hf : FamilyCurve.Along R M f)
    (d : ℕ) (hd : d ≤ between hc i) {m₀ : Option (Fin n)} {ρ δ : ℝ}
    (hw : ∀ a, m₀ = some a → X (atSlot hc i+(d:Fin (k+1))) ∈ edge 0 a)
    (hchart : diskChart 0 R (X (atSlot hc i+(d:Fin (k+1)))) (4*ρ) m₀)
    (hδ : |δ| ≤ ρ) (hρ : 0 < ρ) :
    let j := atSlot hc i
    let s := radial e X j + segmentTime T j d + δ
    s ∈ Icc 0 (M.length 0) ∧ f s =
      foldSite 0 (X (j+(d:Fin (k+1))) + δ • G.entering (j+(d:Fin (k+1)))) m₀ := by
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
  have hp : 0 < M.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr M.nonzero)
  refine hf.visit hn hR h₁ h₂ (ha.time.trans hs) h₃ hw hchart ?_ ?_ ?_
  · have hu : ‖G.entering (j+(d:Fin (k+1)))‖ = 1 :=
      Angular.unit_norm (sub_ne_zero.mpr (H.ne_before _))
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs]
    linarith
  · rw [ht.endpoint,ha.start,ha.departure,←ha.time,line,line,smul_smul,div_mul_cancel₀ _ hp.ne']
    rw [entering,before,if_pos (marked hc i)]
    rfl
  change Path.iso 0 (J.route j d) (line _ _ δ) = _
  rw [ht δ,ha.start,ha.departure,←ha.time,line,line,smul_smul,div_mul_cancel₀ _ hp.ne']
  rw [entering,before,if_pos (marked hc i)]
  rfl

end CornerPlan.Join
end Polygon.Transfer.NormalForm.Sectors
