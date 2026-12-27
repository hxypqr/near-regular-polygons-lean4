import Polygon.OrbitGramRay

/-! # The full moving action is analytic around every interior anchor -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


open scoped ContDiff

theorem CornerPlan.Located.action_analytic (H : G.Located R) (hn : 3 ≤ n) (p : Samples k) :
    let F := frame X G.entering H.unit
    ContDiffAt ℝ ω (fun w : space n × Variables k =>
      Beam.action (beams e T X) G.cutsᶜ w.1 T G.image
        ((F w.2).1 ∘ previous) (F w.2).1 (F w.2).2)
      (0,((0,p),0)) := by
  intro F
  let v₀ : space n × Variables k := (0,((0,p),0))
  have hy (i) : ContDiffAt ℝ ω (fun w : space n × Variables k => (F w.2).1 i) v₀ := by
    change ContDiffAt ℝ ω (fun w : space n × Variables k =>
      X i + (w.2.1.1 i • G.entering i + w.2.2 i • perpendicular (G.entering i))) v₀
    fun_prop
  have he : (F v₀.2).1 = X := by simp [F,v₀,frame_apply]
  unfold Beam.action
  refine ContDiffAt.sum fun i _ => ?_
  refine (show ContDiffAt ℝ ω (fun w : space n × Variables k => w.2.1.2 i) v₀ from
    by fun_prop).mul (ContDiffAt.sub ?_ contDiffAt_const)
  let r := fun w : space n × Variables k => (w.1,(F w.2).1 (previous i),(F w.2).1 i)
  have hr : ContDiffAt ℝ ω r v₀ := contDiffAt_fst.prodMk ((hy _).prodMk (hy _))
  have hh := H.analytic_gap hn i
  rw [show (0,X (previous i),X i) = r v₀ by simp only [r,he];rfl] at hh
  exact hh.comp v₀ hr

theorem Mesh.slotPhase_analytic
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R) (p : Samples S.degree) :
    let A := plan _ _ _ hl
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    let F := frame V A.entering H.unit
    ContDiffAt ℝ ω (fun z : space n × Variables S.degree =>
      Y.slotPhase S w V J l z.1 (F z.2)) (0,((0,p),0)) := by
  intro A J F
  have he : A.cutsᶜ = J := compl_compl _
  rw [← he]
  exact H.action_analytic hn p

end Polygon.Transfer.NormalForm.Sectors

