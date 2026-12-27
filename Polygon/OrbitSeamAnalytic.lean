import Polygon.OrbitSeamFrame

/-! # Dependence of the full-disk phase on shape and positions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing ContDiff
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan MeasureTheory Hexagon.Packet CornerRate
namespace CornerPlan

namespace Join
variable (J : G.Join)

def leg (i : Fin (k+1)) (q : space n × Plane × Plane) :=
  Beam.pathLength (beams e T X) G.cutsᶜ q.1 G.image i
    (Path.iso q.1 (J.word (previous i)) q.2.1) q.2.2

lemma analytic_leg (H : G.Located R) (hn : 3 ≤ n) (i : Fin (k+1)) :
    ContDiffAt ℝ ω (J.leg i) (0,X (previous i),X i) := by
  let j := previous i
  let v : space n × Plane × Plane := (0,X j,X i)
  let f := fun q : space n × Plane × Plane =>
    (q.1,Path.iso q.1 (J.word j) q.2.1,q.2.2)
  have hf : ContDiffAt ℝ ω f v := by
    refine contDiffAt_fst.prodMk (ContDiffAt.prodMk ?_ contDiffAt_snd.snd)
    exact (iso_analytic hn (X i) (X j) (J.word j)).comp (f:=fun z : space n × Plane × Plane =>
      (z.1,z.2.2,z.2.1)) v (by fun_prop)
  have hh := H.analytic_gap hn i
  rw [show (0,X (previous i),X i) = f v by simp [v,f,j,J.fixed]] at hh
  exact hh.comp _ hf

theorem analytic (H : G.Located R) (hn : 3 ≤ n) (p : Samples k) :
    let F := frame X G.entering H.unit
    ContDiffAt ℝ ω (fun w : space n × Variables k =>
      J.phaseAt w.1 (F w.2))
      (0,((0,p),0)) := by
  intro F
  let v₀ : space n × Variables k := (0,((0,p),0))
  have hy (i) : ContDiffAt ℝ ω (fun w : space n × Variables k => (F w.2).1 i) v₀ := by
    change ContDiffAt ℝ ω (fun w : space n × Variables k =>
      X i + (w.2.1.1 i • G.entering i + w.2.2 i • perpendicular (G.entering i))) v₀
    fun_prop
  have he : (F v₀.2).1 = X := by simp [F,v₀,frame_apply]
  unfold phaseAt Beam.action
  refine ContDiffAt.sum fun i _ => ?_
  refine (show ContDiffAt ℝ ω (fun w : space n × Variables k => w.2.1.2 i) v₀ from
    by fun_prop).mul (ContDiffAt.sub ?_ contDiffAt_const)
  let r := fun w : space n × Variables k => (w.1,(F w.2).1 (previous i),(F w.2).1 i)
  have hr : ContDiffAt ℝ ω r v₀ := contDiffAt_fst.prodMk ((hy _).prodMk (hy _))
  have hh := J.analytic_leg H hn i
  rw [show (0,X (previous i),X i) = r v₀ by simp only [r,he];rfl] at hh
  exact hh.comp v₀ hr


def shift (i : Fin (k+1)) (s t : ℝ) (z : space n) :=
  J.leg i (z,X (previous i) + s • G.entering (previous i),X i + t • G.entering i)

lemma shift_time (H : G.Located R) (i : Fin (k+1)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, J.shift i w.1 w.2 0 = T i + w.2 - w.1 := by
  filter_upwards [H.slide_time i] with w hw
  simp only [shift,leg,J.ray]
  exact hw

lemma shift_dist (H : G.Located R) (i : Fin (k+1)) (s t : ℝ) (z : space n) :
    |J.shift i s t z - J.shift i s 0 z| ≤ |t| ∧
    |J.shift i s 0 z - J.shift i 0 0 z| ≤ |s| := by
  have hd {a v : Plane} {r : ℝ} (hv : ‖v‖ = 1) : dist (a+r • v) a = |r| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs]
  simp only [shift,leg,Beam.pathLength,zero_smul,add_zero]
  split
  · unfold trail
    refine ⟨(abs_dist_sub_le _ _ _).trans_eq ?_,?_⟩
    · rw [IsometryEquiv.dist_eq]
      exact hd (H.unit i)
    · rw [dist_comm _ (Path.iso z (J.word _) _),dist_comm _ (Path.iso z (J.word _) _)]
      exact (abs_dist_sub_le _ _ _).trans_eq ((IsometryEquiv.dist_eq _ _ _).trans (hd (H.unit _)))
  · simp only [cornerTime,add_sub_add_left_eq_sub,add_sub_add_right_eq_sub]
    exact ⟨(abs_dist_sub_le _ _ _).trans_eq (hd (H.unit i)),
      (abs_dist_sub_le _ _ _).trans_eq ((IsometryEquiv.dist_eq _ _ _).trans (hd (H.unit _)))⟩

end Join

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
